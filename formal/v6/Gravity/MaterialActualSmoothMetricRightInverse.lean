import Gravity.MaterialActualLocalMetricTestSmooth

/-! Original §9 exact local smooth metric right inverse, now with
regularity of the generated scalar and geometric fields derived
from original smooth data rather than separately assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Filter Matrix
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_local_smooth_metric_right_inverse
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hF : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (N : H→Fin 9→Tangent)
    (C h : H→MaterialSmallMatrix)
    (hN : ∀ i,AnalyticTangent (fun x=>N x i) q)
    (hC : MaterialSmoothRows C q) (hH : MaterialSmoothRows h q)
    (hG : ∀ᶠ x in 𝓝 q,(actualMaterialGramArray κ F U Ui d x).det≠0)
    (normal : ∀ᶠ x in 𝓝 q,∀ a i,targetPair κ (N x a) (targetVelocity F U Ui (d i) x)=0)
    (rank : ∀ᶠ x in 𝓝 q,(actualMaterialNineNormalMatrix κ F U Ui x d (N x)).det≠0)
    (CS : ∀ i j,C q i j=C q j i) (Cn : ∀ᶠ x in 𝓝 q,(C x).det≠0)
    (tt : C q 0 0=1) (sh : ∀ i j,h q i j=h q j i)
    (kernel : ∃ v : Fin 4→ℝ,
      (∑ i,∑ j,C q i j • secondForm F U Ui (d i) (d j) q) =
        ∑ i,v i • targetVelocity F U Ui (d i) q)
    (hCurl : let Γ := actualMaterialRaisedSymbols κ F U Ui d
      materialCurlSquare (d 0) (fun i=>d i.succ)
        (fun x=>actualMaterialDensityOmega d C Γ x 0)
        (fun i x=>actualMaterialDensityOmega d C Γ x i.succ) q≠0) :
    let V := actualMaterialLocalMetricTest κ F U Ui d N C h
    SmoothMaterialTangent V q ∧
      ∀ i j, materialMetricVariation κ F U Ui V (d i) (d j) q=h q i j := by
  intro V
  let Γ := actualMaterialRaisedSymbols κ F U Ui d
  let f := actualMaterialPrescribedHalfTrace C h
  have hΓ := original_actual_raised_symbols_smooth κ hF d hG.self_of_nhds
  have Ω := original_actual_smooth_material_density_Omega d C Γ q hC Cn.self_of_nhds hΓ
  have hf : ContDiffAt ℝ ∞ f q := by
    unfold f actualMaterialPrescribedHalfTrace
    apply ContDiffAt.div_const
    exact ContDiffAt.sum (s:=Finset.univ) (fun i _=>ContDiffAt.sum (s:=Finset.univ)
      (fun j _=>(hC i j).mul (hH i j)))
  have X := original_actual_smooth_material_scalar_lift d C Γ f q hC Cn.self_of_nhds hΓ hf hCurl
  have hv : SmoothMaterialTangent V q :=
    original_actual_local_metric_test_is_smooth κ hF d N C h hN hC hH
      Cn.self_of_nhds hG.self_of_nhds rank.self_of_nhds hCurl
  exact ⟨hv,original_actual_material_local_all_ten_metric_tests κ hF d N C h hG normal rank
    (fun i j=>(hC i j).differentiableAt (by simp)) CS Cn tt sh kernel
    Ω hf hCurl (fun i=>(X i).differentiableAt (by simp)) hv.differentiableMaterialTest⟩

#print axioms original_actual_local_smooth_metric_right_inverse
end SAQG.Sections.Gravity.MaterialGramConnection
