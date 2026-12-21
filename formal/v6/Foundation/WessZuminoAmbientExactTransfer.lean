import Foundation.WessZuminoAmbientChartPrimitive

/-! The ambient cutoff has no spurious exterior derivative on the true
SU(2) fibre. Its derivative is the true punctured-chart derivative on
the active support and vanishes at the omitted pole. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set Filter
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology Classical
namespace SAQG.Foundation.WessZumino

noncomputable def wzSupportPoleWidth (R : ℝ) : ℝ := 1 / (3*(1+3*R^2))

theorem wzSupportPoleWidth_pos (R : ℝ) : 0 < wzSupportPoleWidth R := by
  unfold wzSupportPoleWidth
  positivity

theorem wzStereo_far_when_near_pole (R : ℝ) (hR : 0 ≤ R)
    (U : Mat3) (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hN : su3LastColumn U = su3North) (hO : U ∈ su2StereoOpen)
    (hd : wzSU2PoleDistance U ≤ 2*wzSupportPoleWidth R) :
    R < ‖su2Stereo U‖ := by
  let p := su2Stereo U
  let s := su3Pythagorean5 (su2StereoPad p)
  have hs : 0 < 1+s := by linarith [su3Pythagorean5_nonneg (su2StereoPad p)]
  have hB : 0 < 1+3*R^2 := by positivity
  by_contra hn
  have hc (i : Fin 3) : p i ^ 2 ≤ R^2 := by
    have hi := (norm_le_pi_norm p i).trans (le_of_not_gt hn)
    have hi' : |p i| ≤ R := by simpa only [Real.norm_eq_abs] using hi
    nlinarith [sq_abs (p i),mul_nonneg (abs_nonneg (p i)) (sub_nonneg.mpr hi'),
      mul_nonneg hR (sub_nonneg.mpr hi')]
  have hsB : s ≤ 3*R^2 := by
    change p 0^2+p 1^2+(0:ℝ)^2+0^2+p 2^2 ≤ 3*R^2
    linarith [hc 0,hc 1,hc 2]
  have hInv := wzSU2PoleDistance_inv p
  rw [su2StereoInv_stereo U hU hN hO] at hInv
  have hLower : 2/(1+3*R^2) ≤ wzSU2PoleDistance U := by
    rw [hInv]
    change 2/(1+3*R^2) ≤ 2/(1+s)
    apply (div_le_div_iff₀ hB hs).2
    linarith
  have hδ : 6*wzSupportPoleWidth R = 2/(1+3*R^2) := by
    unfold wzSupportPoleWidth
    field_simp <;> ring
  linarith [wzSupportPoleWidth_pos R]

theorem wzExtDeriv_zero_twoForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : extDeriv (0 : WZTwoFormOn E) x = 0 := by
  ext v
  have hz : DifferentiableAt ℝ (0 : WZTwoFormOn E) x := differentiableAt_const _
  rw [extDeriv_apply hz]
  simp

theorem wzExactPrimitive_chart_zero_outside (α : WZTwoForm) (R : ℝ)
    (hα : ∀ p, R < ‖p‖ → α p = 0) (p : Space3) (hp : R < ‖p‖) :
    extDeriv α p = 0 := by
  have hO : IsOpen {q : Space3 | R < ‖q‖} := isOpen_lt continuous_const continuous_norm
  have hEq : α =ᶠ[𝓝 p] 0 := by
    filter_upwards [hO.mem_nhds hp] with q hq
    exact hα q hq
  rw [hEq.extDeriv_eq,wzExtDeriv_zero_twoForm]

theorem wzAmbientWZPrimitive_exact_active (α : WZTwoForm) (hα : ContDiff ℝ 1 α)
    (δ : ℝ) (hδ : 0 < δ) (U : Mat3) (hU : 2*δ < wzSU2PoleDistance U) :
    extDeriv (wzAmbientWZPrimitive α δ) U =
      (extDeriv α (su2Stereo U)).compContinuousLinearMap (fderiv ℝ su2Stereo U) := by
  let S := {V : Mat3 | 2*δ < wzSU2PoleDistance V}
  have hS : IsOpen S := isOpen_lt continuous_const (wzSU2PoleDistance_contDiff 0).continuous
  have hs (V : Mat3) (hv : V ∈ S) : wzSafeSU2Chart δ V = su2Stereo V :=
    wzSafeSU2Chart_eq δ hδ V (show δ ≤ wzSU2PoleDistance V from by
      have h : 2*δ < wzSU2PoleDistance V := hv
      linarith)
  have hEq : wzAmbientWZPrimitive α δ =ᶠ[𝓝 U] wzPullbackTwoForm α su2Stereo := by
    filter_upwards [hS.mem_nhds hU] with V hv
    have hf : wzSafeSU2Chart δ =ᶠ[𝓝 V] su2Stereo :=
      Filter.eventually_of_mem (hS.mem_nhds hv) (fun W hw => hs W hw)
    have hcut : wzAmbientChartCutoff δ V = 1 :=
      wzAmbientChartCutoff_one δ hδ V (show 2*δ < wzSU2PoleDistance V from hv).le
    simp [wzAmbientWZPrimitive,wzPullbackTwoForm,hcut,hs V hv,hf.fderiv_eq]
  have hD : U ∈ su2StereoOpen := (wzSU2StereoOpen_distance U).2 (by linarith)
  rw [hEq.extDeriv_eq]
  exact extDeriv_pullback (hα.differentiable (by decide) (su2Stereo U))
    ((su2Stereo_contDiffOn 2).contDiffAt (su2StereoOpen_isOpen.mem_nhds hD)) (by simp)

theorem wzAmbientWZPrimitive_exact_on_fibre (α : WZTwoForm) (hα : ContDiff ℝ 1 α)
    (R : ℝ) (hR : 0 ≤ R) (hsupp : ∀ p, R < ‖p‖ → α p = 0)
    (U : Mat3) (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hN : su3LastColumn U = su3North) :
    extDeriv (wzAmbientWZPrimitive α (wzSupportPoleWidth R)) U =
      if U ∈ su2StereoOpen then
        (extDeriv α (su2Stereo U)).compContinuousLinearMap (fderiv ℝ su2Stereo U)
      else 0 := by
  classical
  let δ := wzSupportPoleWidth R
  have hδ : 0 < δ := wzSupportPoleWidth_pos R
  by_cases hd : 2*δ < wzSU2PoleDistance U
  · have hD : U ∈ su2StereoOpen := (wzSU2StereoOpen_distance U).2 (by linarith)
    rw [if_pos hD]
    exact wzAmbientWZPrimitive_exact_active α hα δ hδ U hd
  have hd' : wzSU2PoleDistance U ≤ 2*δ := le_of_not_gt hd
  have hExt : wzAmbientWZPrimitive α δ =ᶠ[𝓝 U] 0 := by
    by_cases hp : wzSU2PoleDistance U < δ
    · exact wzAmbientWZPrimitive_near_pole α δ hδ U hp
    have hD : U ∈ su2StereoOpen := (wzSU2StereoOpen_distance U).2 (by linarith)
    have hp' : δ ≤ wzSU2PoleDistance U := le_of_not_gt hp
    have hR' := wzStereo_far_when_near_pole R hR U hU hN hD hd'
    have hq : R < ‖wzSafeSU2Chart δ U‖ := by rwa [wzSafeSU2Chart_eq δ hδ U hp']
    have hO : IsOpen {V : Mat3 | R < ‖wzSafeSU2Chart δ V‖} :=
      isOpen_lt continuous_const (wzSafeSU2Chart_contDiff δ hδ 0).continuous.norm
    filter_upwards [hO.mem_nhds hq] with V hv
    have hv' : R < ‖wzSafeSU2Chart δ V‖ := hv
    have hZ : (0 : Space3 [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap
        (fderiv ℝ (wzSafeSU2Chart δ) V) = 0 := by
      ext v
      rfl
    simp only [Pi.zero_apply]
    rw [wzAmbientWZPrimitive,wzPullbackTwoForm,hsupp _ hv',hZ,smul_zero]
  change extDeriv (wzAmbientWZPrimitive α δ) U = _
  rw [hExt.extDeriv_eq,wzExtDeriv_zero_twoForm]
  split
  · rename_i hD
    rw [wzExactPrimitive_chart_zero_outside α R hsupp _
      (wzStereo_far_when_near_pole R hR U hU hN hD hd')]
    ext v
    rfl
  · rfl

end SAQG.Foundation.WessZumino
