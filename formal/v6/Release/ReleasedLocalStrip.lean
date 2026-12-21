import Release.ReleasedHighStrip
import Release.ReleasedMeasureUnique

/-! A local measured mass floor gives a uniform true inverse-response
strip estimate, even in the presence of other higher branch thresholds.
No upper bound on their individual densities or PV regularity is assumed. -/
namespace SAQG.Release.ReleasedLocalStrip
open MeasureTheory Set SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.MeasuredTimelike SAQG.Release.ReleasedHighStrip
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ReleasedAnalyticIdentity
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 700000

private theorem local_poisson_floor {s ε y : ℝ} (he : 0<ε)
    (hy : y∈Ioc (s-ε) (s+ε)) : (2*ε)⁻¹≤Boundary.poisson s ε y := by
  have hq : (y-s)^2≤ε^2 := by
    nlinarith [mul_nonneg (show 0≤ε-(y-s) by linarith [hy.2])
      (show 0≤ε+(y-s) by linarith [hy.1])]
  have hD : 0<(y-s)^2+ε^2 := by positivity
  unfold Boundary.poisson
  rw [le_div_iff₀ hD,mul_comm,← div_eq_mul_inv,div_le_iff₀ (show 0<2*ε by positivity)]
  nlinarith

theorem actual_inverse_im_bound_of_local_mass (Q : PositiveShearMeasure)
    (M c b s ε : ℝ) (hM : 0<M) (hc : 0<c) (hb : 0<b) (he : 0<ε)
    (hs : c≤s-ε) (hMass : b*((s+ε)-(s-ε))≤Q.mu.real (Ioc (s-ε) (s+ε))) :
    let K := clampedComplex Q M (Boundary.denominator s ε 0)
    (K⁻¹).im ≤ (M/(32*Real.pi^2)*(b*c^2))⁻¹ := by
  intro K
  haveI : IsFiniteMeasure Q.mu := Q.finite
  let J := Ioc (s-ε) (s+ε)
  let f := fun y => y^2*Boundary.poisson s ε y
  have hf := squaredPoisson_integrable Q.mu s ε he
  have hL (y : ℝ) (hy : y∈J) : c^2*(2*ε)⁻¹≤f y := by
    have hyc : c≤y := hs.trans hy.1.le
    exact mul_le_mul (pow_le_pow_left₀ hc.le hyc _) (local_poisson_floor he hy)
      (by positivity) (sq_nonneg y)
  have h₁ : Q.mu.real J*(c^2*(2*ε)⁻¹)≤∫ y in J, f y ∂Q.mu := by
    have H := setIntegral_mono_on (integrableOn_const (by finiteness : Q.mu J ≠ ∞))
      hf.integrableOn (measurableSet_Ioc (a:=s-ε) (b:=s+ε)) hL
    simpa only [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ] using H
  have h₂ : b*c^2≤Q.mu.real J*(c^2*(2*ε)⁻¹) := by
    have h := mul_le_mul_of_nonneg_right hMass (by positivity : 0≤c^2*(2*ε)⁻¹)
    have hEq : b*(s+ε-(s-ε))*(c^2*(2*ε)⁻¹)=b*c^2 := by
      field_simp [he.ne'] <;> ring
    rw [hEq] at h
    exact h
  have h₃ := setIntegral_le_integral (s:=J) hf
    (ae_of_all _ fun y => (by unfold f Boundary.poisson; positivity : 0≤f y))
  have hSpec := clamped_lip_im_exact Q M s ε he
  let A := M/(32*Real.pi^2)*(b*c^2)
  have hA : 0<A := by unfold A; positivity
  have h₄ : A≤-K.im := by
    have hh := mul_le_mul_of_nonneg_left (h₂.trans (h₁.trans h₃))
      (by positivity : 0≤M/(32*Real.pi^2))
    change -2*K.im = 2*(M/(32*Real.pi^2))*(∫ y, f y ∂Q.mu) at hSpec
    change M/(32*Real.pi^2)*(b*c^2)≤_
    linarith
  have hpos := hA.trans_le h₄
  have hn : 0<Complex.normSq K := by
    rw [Complex.normSq_apply]
    nlinarith [sq_pos_of_ne_zero (show K.im≠0 by linarith)]
  change (K⁻¹).im≤A⁻¹
  rw [Complex.inv_im]
  calc
    _ ≤ (-K.im)⁻¹ := by
      rw [div_le_iff₀ hn,mul_comm,← div_eq_mul_inv,le_div_iff₀ hpos,Complex.normSq_apply]
      nlinarith [sq_nonneg K.re]
    _ ≤ _ := inv_anti₀ hA h₄

#print axioms actual_inverse_im_bound_of_local_mass
end
end SAQG.Release.ReleasedLocalStrip
