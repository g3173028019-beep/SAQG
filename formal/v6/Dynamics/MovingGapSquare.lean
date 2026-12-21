import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Field

/-! §21's exact complex normal/relative aperture and the clamped
single-oscillator minimum, before taking the positive spectral average. -/
namespace SAQG.Full.Dynamics
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000

theorem aperture_complex_channel_completion (z s : ℝ) (h r : ℂ) :
    z*‖h‖^2 + 2*z*(star h*r).re + (z+s)*‖r‖^2 =
    z*‖h+r‖^2 + s*‖r‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem aperture_complex_channel_clamp (z s : ℝ) (h r : ℂ) (hgap : 0<z+s) :
    z*‖h+r‖^2 + s*‖r‖^2 =
      (z+s)*‖r+Complex.ofReal (z/(z+s))*h‖^2 + (z*s/(z+s))*‖h‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  field_simp [hgap.ne']
  <;> ring

theorem aperture_complex_channel_minimum (z s : ℝ) (h : ℂ) (hgap : 0<z+s) :
    IsLeast (Set.range (fun r : ℂ => z*‖h+r‖^2+s*‖r‖^2))
      ((z*s/(z+s))*‖h‖^2) := by
  constructor
  · refine ⟨-(Complex.ofReal (z/(z+s))*h),?_⟩
    dsimp only
    rw [aperture_complex_channel_clamp z s _ _ hgap]
    simp
  · rintro _ ⟨r,rfl⟩
    dsimp only
    rw [aperture_complex_channel_clamp z s h r hgap]
    linarith [mul_nonneg hgap.le (sq_nonneg ‖r+Complex.ofReal (z/(z+s))*h‖)]

/-- Complex velocity block on any finite positive spectral inventory.
The oscillator gaps enter the stiffness, not this kinetic PSD test. -/
theorem aperture_finite_complex_kinetic_iff {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0≤w i) (F : ℝ) :
    (∀ (h : ℂ) (r : ι → ℂ),
      0 ≤ F*‖h‖^2 + ∑ i, w i*(2*(star h*r i).re+‖r i‖^2)) ↔
      0≤F-∑ i, w i := by
  have eq (h : ℂ) (r : ι → ℂ) :
      F*‖h‖^2 + ∑ i, w i*(2*(star h*r i).re+‖r i‖^2) =
      (F-∑ i, w i)*‖h‖^2 + ∑ i, w i*‖h+r i‖^2 := by
    have hpoint (i : ι) := aperture_complex_channel_completion 1 0 h (r i)
    have hsum :
        (∑ i, w i*‖h+r i‖^2) = ∑ i, (w i*‖h‖^2 + w i*(2*(star h*r i).re+‖r i‖^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [one_mul,add_zero,zero_mul] at hpoint
      rw [← hpoint]
      ring
    rw [hsum,Finset.sum_add_distrib,← Finset.sum_mul]
    ring
  constructor
  · intro h
    have h' := h 1 (fun _ => -1)
    rw [eq] at h'
    simpa using h'
  · intro h h0 r
    rw [eq]
    exact add_nonneg (mul_nonneg h (sq_nonneg _))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))

#print axioms aperture_complex_channel_completion
#print axioms aperture_complex_channel_clamp
#print axioms aperture_complex_channel_minimum
#print axioms aperture_finite_complex_kinetic_iff
end
end SAQG.Full.Dynamics
