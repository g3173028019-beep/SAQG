import Dynamics.RingSeamCurvature
import Dynamics.RingS2Series
import Dynamics.RingWeakImageBessel

/-! The one-level weak-load limit is the existing actual same-support
response, and its exact log-circle derivative contains the source's
S₂(r)-12 S₂(2r). No unproved Bessel derivative is needed: the existing
original proper-time pressure is already proved to be K₀. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SAQG.Full.Dynamics.RingS2

private theorem image_sum_periodic_pressure (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    (∑' w : ℤ, pointPressure (m^2) w l) = 2*l^2*S2 (m*l) := by
  let f := fun w : ℤ => pointPressure (m^2) w l
  let F := fun n : ℕ => f (n:ℤ)
  have hS : Summable f := by
    simpa only [mul_zero,Real.cos_zero,one_mul,f,ringPressureImage,ringImageBody,kineticPairHeat,pointRingHeat,
      pointPressure] using windingPressure_summable (kineticPairHeat m hm) 0 l hl
  have hF := (summable_int_iff_summable_nat_and_neg.mp hS).1
  have he : f.Even := by intro w; simp [f,pointPressure,Int.cast_neg,neg_mul,ringRadius]
  have h0 : f 0 = 0 := by simp [f,pointPressure,ringRadius]
  change (∑' w : ℤ, f w) = _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat he hS,h0,zero_add]
  have hP : (∑' n : ℕ+, f n) = ∑' n, F n := by
    have H := (tsum_pnat_eq_tsum_succ (f := F))
    rw [hF.tsum_eq_zero_add]
    simpa only [F,Nat.cast_zero,h0,zero_add] using H
  rw [hP,show F = (fun n : ℕ => l^2*((n:ℝ)^2*windingKZero ((n:ℝ)*(m*l)))) from
    funext (fun n => pointPressure_nat m l n hm hl),tsum_mul_left,two_nsmul]
  unfold S2
  ring

private theorem periodic_log_deriv (m l₀ u : ℝ) (hm : 0 < m) (hl₀ : 0 < l₀) :
    let P := kineticPairHeat m hm
    let l := seamLogLength l₀ u
    HasDerivAt (fun v => ringImageEnergy P 0 (seamLogLength l₀ v))
      (-(l^2/(4*Real.pi))*S2 (m*l)) u := by
  intro P l
  have hl : 0 < l := by unfold l seamLogLength; positivity
  have hℓ : HasDerivAt (seamLogLength l₀) l u := (Real.hasDerivAt_exp u).const_mul l₀
  have hR := ringImageEnergy_hasDeriv P 0 l hl
  have hD := (hR.comp u hℓ)
  simp only [mul_zero, Real.cos_zero,one_mul] at hD
  have he (w : ℤ) : -l*ringRate P w l = pointPressure (m^2) w l := by
    rw [← ringPressureImage_eq_rate P w l hl]
    rfl
  have hSum := image_sum_periodic_pressure m l hm hl
  simp_rw [←he] at hSum
  rw [tsum_mul_left] at hSum
  have h : ((8*Real.pi)⁻¹ * ∑' w : ℤ, ringRate P w l)*l =
      -(l^2/(4*Real.pi))*S2 (m*l) := by
    calc
      _ = (8*Real.pi)⁻¹ * -(-l * ∑' w : ℤ, ringRate P w l) := by ring
      _ = _ := by rw [hSum]; field_simp [Real.pi_ne_zero]; ring
  rw [h] at hD
  exact hD

theorem weak_seam_log_derivative_S2 (m l₀ u : ℝ) (hm : 0 < m) (hl₀ : 0 < l₀) :
    let l := seamLogLength l₀ u
    HasDerivAt (seamLogDensity (kineticPairHeat m hm) l₀)
      (l^2/(8*Real.pi)*(S2 (m*l)-12*S2 (2*(m*l)))) u := by
  intro l
  let P := kineticPairHeat m hm
  let D := fun v => ringImageEnergy P 0 (seamLogLength l₀ v)
  let D₂ := fun v => ringImageEnergy P 0 (seamLogLength (2*l₀) v)
  have hℓ (v : ℝ) : seamLogLength (2*l₀) v = 2*seamLogLength l₀ v := by
    unfold seamLogLength; ring
  have hd (v : ℝ) : seamLogDensity P l₀ v = (3*D₂ v-D v)/2 := by
    have hv : 0 < seamLogLength l₀ v := by unfold seamLogLength; positivity
    unfold seamLogDensity seamMeanDensity D D₂
    rw [hℓ,ring_antiperiodic_image_doubling P _ hv]
    ring
  rw [show seamLogDensity P l₀ = (fun v => (3*D₂ v-D v)/2) from funext hd]
  have H := (((periodic_log_deriv m (2*l₀) u hm (by positivity)).const_mul 3).sub
    (periodic_log_deriv m l₀ u hm hl₀)).div_const 2
  convert H using 1
  rw [hℓ]
  change l^2/(8*Real.pi)*(S2 (m*l)-12*S2 (2*(m*l))) =
    (3*(-((2*l)^2/(4*Real.pi))*S2 (m*(2*l)))-(-(l^2/(4*Real.pi))*S2 (m*l)))/2
  rw [show m*(2*l) = 2*(m*l) by ring]
  field_simp [Real.pi_ne_zero]
  ring

#print axioms weak_seam_log_derivative_S2
end SAQG.Full.Dynamics.RingS2
