import Foundation.WessZuminoExactFormBox
import Foundation.WessZuminoSU2Stereo
import Foundation.WessZuminoSimplexExtension

/-! A globally smooth ambient matrix extension of the compact
stereographic primitive. The safe denominator is positive and
recovers the true punctured chart on the active cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Set Filter
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

def wzSU2PoleDistance (U : Mat3) : ℝ := 1-(U 0 0).re

theorem wzSU2PoleDistance_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n wzSU2PoleDistance :=
  contDiff_const.sub (Complex.reCLM.contDiff.comp (su3EntryCLM 0 0).contDiff)

theorem wzSU2StereoOpen_distance (U : Mat3) : U ∈ su2StereoOpen ↔ wzSU2PoleDistance U ≠ 0 := by
  change (U 0 0).re ≠ 1 ↔ 1-(U 0 0).re ≠ 0
  rw [sub_ne_zero,ne_comm]

noncomputable def wzChartFloorTransition (δ d : ℝ) : ℝ :=
  Real.smoothTransition ((2*d-δ)/δ)

noncomputable def wzChartSafeFloor (δ d : ℝ) : ℝ :=
  wzChartFloorTransition δ d * d + (1-wzChartFloorTransition δ d)*δ

theorem wzChartSafeFloor_pos (δ d : ℝ) (hδ : 0 < δ) : 0 < wzChartSafeFloor δ d := by
  by_cases h : d ≤ δ/2
  · have hr : (2*d-δ)/δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    simp [wzChartSafeFloor,wzChartFloorTransition,Real.smoothTransition.zero_of_nonpos hr,hδ]
  · have hd : 0 < d := by linarith
    have h0 := Real.smoothTransition.nonneg ((2*d-δ)/δ)
    have h1 := Real.smoothTransition.le_one ((2*d-δ)/δ)
    change 0 < Real.smoothTransition ((2*d-δ)/δ)*d +
      (1-Real.smoothTransition ((2*d-δ)/δ))*δ
    by_cases ht : 0 < Real.smoothTransition ((2*d-δ)/δ)
    · exact add_pos_of_pos_of_nonneg (mul_pos ht hd) (mul_nonneg (sub_nonneg.mpr h1) hδ.le)
    · have he : Real.smoothTransition ((2*d-δ)/δ) = 0 := le_antisymm (le_of_not_gt ht) h0
      simp [he,hδ]

theorem wzChartSafeFloor_eq (δ d : ℝ) (hδ : 0 < δ) (hd : δ ≤ d) :
    wzChartSafeFloor δ d = d := by
  have ht : 1 ≤ (2*d-δ)/δ := (le_div_iff₀ hδ).2 (by linarith)
  simp [wzChartSafeFloor,wzChartFloorTransition,Real.smoothTransition.one_of_one_le ht]

theorem wzChartSafeFloor_contDiff (δ : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (wzChartSafeFloor δ) := by
  have hArg : ContDiff ℝ n (fun d : ℝ => (2*d-δ)/δ) :=
    ((contDiff_const.mul contDiff_id).sub contDiff_const).div_const δ
  have hT : ContDiff ℝ n Real.smoothTransition := Real.smoothTransition.contDiff
  have ht : ContDiff ℝ n (wzChartFloorTransition δ) := hT.comp hArg
  exact (ht.mul contDiff_id).add ((contDiff_const.sub ht).mul contDiff_const)

def wzSU2Horizontal (U : Mat3) : Space3 :=
  ![(U 0 1).re,(U 0 1).im,(U 0 0).im]

theorem wzSU2Horizontal_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n wzSU2Horizontal := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp (su3EntryCLM 0 1).contDiff
  · exact Complex.imCLM.contDiff.comp (su3EntryCLM 0 1).contDiff
  · exact Complex.imCLM.contDiff.comp (su3EntryCLM 0 0).contDiff

theorem wzSU2Stereo_reexpress (U : Mat3) :
    su2Stereo U = (wzSU2PoleDistance U)⁻¹ • wzSU2Horizontal U := by
  funext i
  fin_cases i <;> rfl

noncomputable def wzSafeSU2Chart (δ : ℝ) (U : Mat3) : Space3 :=
  (wzChartSafeFloor δ (wzSU2PoleDistance U))⁻¹ • wzSU2Horizontal U

theorem wzSafeSU2Chart_contDiff (δ : ℝ) (hδ : 0 < δ) (n : ℕ∞) :
    ContDiff ℝ n (wzSafeSU2Chart δ) :=
  (((wzChartSafeFloor_contDiff δ n).comp (wzSU2PoleDistance_contDiff n)).inv
    (fun U => (wzChartSafeFloor_pos δ _ hδ).ne')).smul (wzSU2Horizontal_contDiff n)

theorem wzSafeSU2Chart_eq (δ : ℝ) (hδ : 0 < δ) (U : Mat3)
    (hU : δ ≤ wzSU2PoleDistance U) : wzSafeSU2Chart δ U = su2Stereo U := by
  rw [wzSafeSU2Chart,wzChartSafeFloor_eq δ _ hδ hU,wzSU2Stereo_reexpress]

noncomputable def wzAmbientChartCutoff (δ : ℝ) (U : Mat3) : ℝ :=
  Real.smoothTransition ((wzSU2PoleDistance U-δ)/δ)

theorem wzAmbientChartCutoff_contDiff (δ : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (wzAmbientChartCutoff δ) := by
  have hD : ContDiff ℝ n wzSU2PoleDistance := wzSU2PoleDistance_contDiff n
  have hArg : ContDiff ℝ n (fun U => (wzSU2PoleDistance U-δ)/δ) :=
    (hD.sub contDiff_const).div_const δ
  have hT : ContDiff ℝ n Real.smoothTransition := Real.smoothTransition.contDiff
  exact hT.comp hArg

theorem wzAmbientChartCutoff_zero (δ : ℝ) (hδ : 0 < δ) (U : Mat3)
    (hU : wzSU2PoleDistance U ≤ δ) : wzAmbientChartCutoff δ U = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hU) hδ.le)

theorem wzAmbientChartCutoff_one (δ : ℝ) (hδ : 0 < δ) (U : Mat3)
    (hU : 2*δ ≤ wzSU2PoleDistance U) : wzAmbientChartCutoff δ U = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).2 (by linarith))

noncomputable def wzAmbientWZPrimitive (α : WZTwoForm) (δ : ℝ) : WZTwoFormOn Mat3 :=
  fun U => wzAmbientChartCutoff δ U • wzPullbackTwoForm α (wzSafeSU2Chart δ) U

theorem wzAmbientWZPrimitive_contDiff (α : WZTwoForm) (hα : ContDiff ℝ 1 α)
    (δ : ℝ) (hδ : 0 < δ) : ContDiff ℝ 1 (wzAmbientWZPrimitive α δ) :=
  (wzAmbientChartCutoff_contDiff δ 1).smul
    (wzPullbackTwoForm_contDiff α hα _ (wzSafeSU2Chart_contDiff δ hδ 2))

theorem wzSU2PoleDistance_inv (p : Space3) :
    wzSU2PoleDistance (su2StereoInv p) = 2 / (1+su3Pythagorean5 (su2StereoPad p)) := by
  let s := su3Pythagorean5 (su2StereoPad p)
  have hs : 0 < 1+s := by linarith [su3Pythagorean5_nonneg (su2StereoPad p)]
  change 1-(s-1)/(1+s) = 2/(1+s)
  field_simp
  ring

theorem wzAmbientWZPrimitive_near_pole (α : WZTwoForm) (δ : ℝ) (hδ : 0 < δ)
    (U : Mat3) (hd : wzSU2PoleDistance U < δ) :
    wzAmbientWZPrimitive α δ =ᶠ[𝓝 U] 0 := by
  have hO : IsOpen {V : Mat3 | wzSU2PoleDistance V < δ} :=
    isOpen_lt (wzSU2PoleDistance_contDiff 0).continuous continuous_const
  filter_upwards [hO.mem_nhds hd] with V hv
  have hv' : wzSU2PoleDistance V < δ := hv
  simp [wzAmbientWZPrimitive,wzAmbientChartCutoff_zero δ hδ V hv'.le]

end SAQG.Foundation.WessZumino
