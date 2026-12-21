import Gravity.MaterialActualComputedCKernel
import Gravity.MaterialActualSmoothMetricRightInverse

/-! The missing contraction in the original local smooth ten-component
metric lift is the same computed normalized cofactor, not supplied as
an independent C with a postulated tangent-kernel relation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_computed_C_local_smooth_metric_right_inverse
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hF : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (N : H→Fin 9→Tangent)
    (c : Fin 4→Fin 4→Fin 4→ℝ) (a : Fin 4→Fin 4→Fin 9→ℝ)
    (h : H→MaterialSmallMatrix)
    (hN : ∀ i,AnalyticTangent (fun x=>N x i) q)
    (hH : MaterialSmoothRows h q) (sh : ∀ i j,h q i j=h q j i)
    (hG : ∀ᶠ x in 𝓝 q,(actualMaterialGramArray κ F U Ui d x).det≠0)
    (normal : ∀ᶠ x in 𝓝 q,∀ k i,targetPair κ (N x k) (targetVelocity F U Ui (d i) x)=0)
    (rank : ∀ᶠ x in 𝓝 q,(actualMaterialNineNormalMatrix κ F U Ui x d (N x)).det≠0)
    (split : ∀ i j,secondForm F U Ui (d i) (d j) q =
      (∑ k,c i j k • targetVelocity F U Ui (d k) q)+(∑ k,a i j k • N q k)) :
    let C := fun x=>actualMaterialMissingArray κ F U Ui x d (N x)
    MaterialSmoothRows C q →
    (∀ᶠ x in 𝓝 q,(C x).det≠0) →
    (let Γ := actualMaterialRaisedSymbols κ F U Ui d
     materialCurlSquare (d 0) (fun i=>d i.succ)
        (fun x=>actualMaterialDensityOmega d C Γ x 0)
        (fun i x=>actualMaterialDensityOmega d C Γ x i.succ) q≠0) →
    let V := actualMaterialLocalMetricTest κ F U Ui d N C h
    SmoothMaterialTangent V q ∧
      ∀ i j, materialMetricVariation κ F U Ui V (d i) (d j) q=h q i j := by
  intro C hC Cn hCurl
  have kernel := original_actual_computed_C_kernel_is_tangent κ hF d (N q) c a
    normal.self_of_nhds split rank.self_of_nhds
  obtain ⟨ntt,nsymm⟩ := original_actual_material_missing_array_tt_and_symm κ F U Ui q d (N q)
  exact original_actual_local_smooth_metric_right_inverse κ hF d N C h hN hC hH hG
    normal rank nsymm Cn ntt sh kernel hCurl

#print axioms original_actual_computed_C_local_smooth_metric_right_inverse
end SAQG.Sections.Gravity.MaterialGramConnection
