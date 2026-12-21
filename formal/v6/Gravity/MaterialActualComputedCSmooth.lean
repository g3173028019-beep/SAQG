import Gravity.MaterialActualComputedCMetricRightInverse

/-! The exact computed C is smoothly regular on the native analytic
germ with the same nonsingular physical nine-row matrix. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem materialNineSymmetricCoefficients_smooth
    (w : H→Fin 9→ℝ) (q : H) (hw : ∀ i,ContDiffAt ℝ ∞ (fun x=>w x i) q) :
    MaterialSmoothRows (fun x=> materialNineSymmetricCoefficients (w x)) q := by
  intro i j
  have h₂ (k : Fin 9) : ContDiffAt ℝ ∞ (fun x=>w x k/2) q := (hw k).div_const 2
  fin_cases i <;> fin_cases j <;> simp [materialNineSymmetricCoefficients] <;>
    first | exact contDiffAt_const | exact h₂ _ | exact hw _

theorem original_actual_computed_C_is_smooth
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hF : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (N : H→Fin 9→Tangent)
    (hN : ∀ i,AnalyticTangent (fun x=>N x i) q)
    (rank : (actualMaterialNineNormalMatrix κ F U Ui q d (N q)).det≠0) :
    MaterialSmoothRows (fun x=>actualMaterialMissingArray κ F U Ui x d (N x)) q := by
  let M := fun x=>actualMaterialNineNormalMatrix κ F U Ui x d (N x)
  have ms : MaterialSmoothRows M q := by
    intro i j
    have B := secondForm_analytic hF.lab hF.compact hF.inverse
      (d (materialNineMetricPair i).1) (d (materialNineMetricPair i).2)
    change ContDiffAt ℝ ∞ (fun x=>-2*targetPair κ (N x j) (secondForm F U Ui
      (d (materialNineMetricPair i).1) (d (materialNineMetricPair i).2) x)) q
    exact contDiffAt_const.mul ((targetPair_analytic κ (hN j) B).contDiffAt.of_le le_top)
  let b := fun x i=>actualMaterialNormalTensor κ F U Ui x d (N x i) 0 0
  have bs (i : Fin 9) : ContDiffAt ℝ ∞ (fun x=>b x i) q := by
    have B := secondForm_analytic hF.lab hF.compact hF.inverse (d 0) (d 0)
    change ContDiffAt ℝ ∞ (fun x=>-2*targetPair κ (N x i) (secondForm F U Ui (d 0) (d 0) x)) q
    exact contDiffAt_const.mul ((targetPair_analytic κ (hN i) B).contDiffAt.of_le le_top)
  let w := fun x=>actualMaterialMissingWeights κ F U Ui x d (N x)
  have Ws (j : Fin 9) : ContDiffAt ℝ ∞ (fun x=> w x j) q := by
    change ContDiffAt ℝ ∞ (fun x=>-(∑ i,b x i*((M x)⁻¹) i j)) q
    exact (ContDiffAt.sum (s:=Finset.univ) (fun i _=>(bs i).mul (ms.inv rank i j))).neg
  exact materialNineSymmetricCoefficients_smooth w q Ws

theorem original_actual_native_computed_cofactor_metric_right_inverse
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
    (∀ᶠ x in 𝓝 q,(C x).det≠0) →
    (let Γ := actualMaterialRaisedSymbols κ F U Ui d
     materialCurlSquare (d 0) (fun i=>d i.succ)
        (fun x=>actualMaterialDensityOmega d C Γ x 0)
        (fun i x=>actualMaterialDensityOmega d C Γ x i.succ) q≠0) →
    let V := actualMaterialLocalMetricTest κ F U Ui d N C h
    SmoothMaterialTangent V q ∧
      ∀ i j, materialMetricVariation κ F U Ui V (d i) (d j) q=h q i j := by
  intro C Cn curl
  exact original_actual_computed_C_local_smooth_metric_right_inverse κ
    hF d N c a h hN hH sh hG normal rank split
    (original_actual_computed_C_is_smooth κ hF d N hN rank.self_of_nhds) Cn curl

#print axioms original_actual_computed_C_is_smooth
#print axioms original_actual_native_computed_cofactor_metric_right_inverse
end SAQG.Sections.Gravity.MaterialGramConnection
