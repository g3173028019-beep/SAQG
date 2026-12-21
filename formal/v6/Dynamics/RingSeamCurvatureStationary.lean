import Dynamics.RingSeamCurvature

noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics

theorem seamLog_linear_winding_cancel (P : PositiveRingHeat) (l₀ u : ℝ) (hl₀ : 0 < l₀)
    (hstat : deriv (seamLogDensity P l₀) u = 0) :
    let l := seamLogLength l₀ u
    (∫ t, P.H t * (∑' w : ℤ, 4*ringRadius w l t *
      seamWindingWeight w * Real.exp (-ringRadius w l t)) ∂ringTime) = 0 := by
  intro l
  let f := fun t => P.H t*(∑' w : ℤ, -2*ringRadius w l t*
      seamWindingWeight w*Real.exp (-ringRadius w l t))
  have hd := (seamLogDensity_hasDeriv P l₀ u hl₀).deriv
  rw [seamLogDifferential_integral P 1 l (by unfold l seamLogLength; positivity)] at hd
  rw [hstat] at hd
  have hb : (8*Real.pi)⁻¹ * (∫ t, f t ∂ringTime) = 0 := by
    simpa only [seamLogMoment,ite_true,f] using hd.symm
  have hcancel : (∫ t, f t ∂ringTime) = 0 :=
    (mul_eq_zero.mp hb).resolve_left (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have h (t : ℝ) : P.H t*(∑' w : ℤ, 4*ringRadius w l t*
      seamWindingWeight w*Real.exp (-ringRadius w l t)) = -2*f t := by
    unfold f
    rw [mul_left_comm (-2)]
    apply congrArg (P.H t * ·)
    rw [← tsum_mul_left]
    exact tsum_congr (fun _ => by ring)
  simp_rw [h]
  rw [integral_const_mul,hcancel,mul_zero]

/-- Exact mechanical curvature comparison at fixed normal charge. No
path-dependent actuator or join work is included, in agreement with the
source's flat-seam and fixed-F premises. -/
theorem fixedF_logPotential_stationary_curvature (P : PositiveRingHeat) (M l₀ : ℝ)
    (hl₀ : 0 < l₀) (hstat : deriv (seamLogDensity P l₀) 0 = 0) :
    let F := M*seamMeanDensity P l₀/(4*Real.pi)
    HasDerivAt (deriv (fun u => fixedSeamPotential P (2*M) F (seamLogLength l₀ u)))
      (l₀*(2*M)*seamLogDifferential P 2 l₀) 0 := by
  intro F
  let ℓ := seamLogLength l₀
  let J := seamLogDensity P l₀
  let E := fun u => fixedSeamPotential P (2*M) F (ℓ u)
  let B := fun u => 2*M*(J u-seamMeanDensity P l₀)
  let B₁ := fun u => 2*M*deriv J u
  have hℓ (u : ℝ) : HasDerivAt ℓ (ℓ u) u := (Real.hasDerivAt_exp u).const_mul l₀
  have hℓ₀ : ℓ 0 = l₀ := by simp [ℓ,seamLogLength]
  have hB (u : ℝ) : HasDerivAt B (B₁ u) u :=
    (((seamLogDensity_hasDeriv P l₀ u hl₀).differentiableAt.hasDerivAt).sub_const _).const_mul _
  have hB₀ : B 0 = 0 := by simp [B,J,seamLogDensity,seamLogLength]
  have hB₁₀ : B₁ 0 = 0 := by simp [B₁,J,hstat]
  have hB₁ : HasDerivAt B₁ (2*M*seamLogDifferential P 2 l₀) 0 := by
    have H := (seamLogDensity_hasSecondDeriv P l₀ 0 hl₀).const_mul (2*M)
    simpa only [B₁,J,seamLogLength,Real.exp_zero,mul_one] using H
  have hE : E = fun u => ℓ u * B u := by
    funext u
    unfold E fixedSeamPotential F B J seamLogDensity ℓ
    field_simp [Real.pi_ne_zero]
    ring
  have hE' : deriv E = fun u => ℓ u*B u+ℓ u*B₁ u := by
    funext u
    rw [hE]
    change deriv (ℓ * B) u = _
    simpa only [Pi.mul_apply,add_comm,mul_comm] using ((hℓ u).mul (hB u)).deriv
  have H := ((hℓ 0).mul (hB 0)).add ((hℓ 0).mul hB₁)
  change HasDerivAt (deriv E) _ 0
  rw [hE']
  change HasDerivAt (ℓ * B + ℓ * B₁) _ _
  simpa only [hℓ₀,hB₀,hB₁₀,Pi.mul_apply,Pi.add_apply,mul_zero,zero_add,add_zero,mul_assoc] using H

#print axioms seamLog_linear_winding_cancel
#print axioms fixedF_logPotential_stationary_curvature
end SAQG.Full.Dynamics
