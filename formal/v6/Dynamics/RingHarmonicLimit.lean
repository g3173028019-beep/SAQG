import Dynamics.RingWindingPhase
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! At fixed physical pair of masses and proper time, each genuinely
nonzero winding disappears along large integer lab harmonics. -/
noncomputable section
open Filter Topology intervalIntegral
namespace SAQG.Full.Dynamics

theorem winding_filter_harmonic_ratio_limit (D B : ℝ) (hB : B ≠ 0) :
    Tendsto (fun h : ℕ => D^2/(D^2+(B*(h:ℝ))^2)) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun v => (D*v)^2/((D*v)^2+B^2)
  have hf : ContinuousAt f 0 := by
    have hP : ContinuousAt (fun v : ℝ => (D*v)^2) 0 :=
      ((continuousAt_const (y:=D)).mul continuousAt_id).pow 2
    have hQ : ContinuousAt (fun v : ℝ => (D*v)^2+B^2) 0 := hP.add continuousAt_const
    have hn : (D*(0:ℝ))^2+B^2 ≠ 0 := by simpa using pow_ne_zero 2 hB
    exact hP.div hQ hn
  have H := hf.tendsto.comp (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ))
  have h0 : f 0 = 0 := by simp [f]
  rw [h0] at H
  apply H.congr'
  filter_upwards [eventually_ne_atTop 0] with h hh
  have hh' : (h:ℝ) ≠ 0 := by exact_mod_cast hh
  have hd₁ : D^2+(B*(h:ℝ))^2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hB hh'))).ne'
  have hd₂ : (D*(h:ℝ)⁻¹)^2+B^2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hB)).ne'
  change f ((h:ℝ)⁻¹) = _
  unfold f
  field_simp [hh',hd₁,hd₂]

theorem winding_pair_harmonic_integral_limit (A B t : ℝ) (w : ℤ) (hw : w ≠ 0) :
    Tendsto (fun h : ℕ => ∫ u in (0:ℝ)..1,
      windingPairWeight A B t 0 u * Real.cos ((((w*(h:ℤ)):ℤ):ℝ)*(2*Real.pi)*u))
      atTop (𝓝 0) := by
  let D := t*(B-A)
  let N := (w:ℝ)*(2*Real.pi)
  let C := ∫ u in (0:ℝ)..1, Real.exp (-t*mixedWindingMass A B u)
  have hw' : (w:ℝ) ≠ 0 := by exact_mod_cast hw
  have hN : N ≠ 0 := mul_ne_zero hw' (by positivity)
  have H := (winding_filter_harmonic_ratio_limit D N hN).mul_const C
  simp only [zero_mul] at H
  apply H.congr'
  filter_upwards [eventually_ne_atTop 0] with h hh
  have hh' : (h:ℤ) ≠ 0 := by exact_mod_cast hh
  have H := actual_winding_mass_filter A B t (w*(h:ℤ)) (mul_ne_zero hw hh')
  have e : (((w*(h:ℤ)):ℤ):ℝ)*(2*Real.pi) = N*(h:ℝ) := by
    unfold N
    push_cast
    ring
  simpa only [windingPairWeight, mul_zero,add_zero,e,D,C] using H.symm

#print axioms winding_filter_harmonic_ratio_limit
#print axioms winding_pair_harmonic_integral_limit
end SAQG.Full.Dynamics
