import Gravity.MaterialActualNativeWholeDifferential

/-! Discharge the last finite local regularity premise in the
assembled physical differential using the actual expression
compiler, with exact decoded coordinate equality. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Matrix Set Filter
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open MaterialLinearExpression
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark

private theorem offset_smooth_from_rows (v : MovingInput→FieldOffsets) (q : MovingInput)
    (h : ∀ i,ContDiffAt ℝ ∞ (fun x=>v x i) q) :
    ContDiffAt ℝ ∞ (fun x=>offsetDirection (v x)) q :=
  (ContinuousLinearMap.inr ℝ Spacetime FieldOffsets).contDiff.contDiffAt.comp q (contDiffAt_pi.2 h)

theorem original_actual_computed_native_offset_regular_on
    (p : ChartParameters) (d : Fin 4→MovingInput) (N : MovingInput→Fin 9→Tangent)
    (h : MovingInput→MaterialSmallMatrix) {O : Set MovingInput} (hO : IsOpen O)
    (data : ∀ q∈O,OriginalNativeAxialCollarData p d N q)
    (sh : ∀ q∈O,MaterialSmoothRows h q) :
    ∀ q∈O,ContDiffAt ℝ ∞ (nativeComputedMetricOffset p d N h) q := by
  let C := nativeComputedMissing p d N
  have F (q : MovingInput) (hq : q∈O) := (data q hq).physical
  have N' (q : MovingInput) (hq : q∈O) := (data q hq).normals
  have G (q : MovingInput) (hq : q∈O) := (data q hq).gramRegular.self_of_nhds
  have R (q : MovingInput) (hq : q∈O) := (data q hq).normalRank.self_of_nhds
  have CD (q : MovingInput) (hq : q∈O) := (data q hq).CRegular.self_of_nhds
  have DD (q : MovingInput) (hq : q∈O) := (data q hq).decoderRegular.self_of_nhds
  have Q (q : MovingInput) (hq : q∈O) :
      actualMetricCurlDenominator d C
        (actualMaterialRaisedSymbols p.κ (movingLaboratory p) (movingU p) (movingInv p) d) q≠0 :=
    (data q hq).curlRegular
  have ec (j : Fin 13) := original_computed_metric_expression_coefficients p.κ
    (movingLaboratory p) (movingU p) (movingInv p) d N (actualTameNativeReading j) O
    F N' G R CD Q
  have eD (i : Fin 13) : SmoothCoefficients O (actualTameDecodedMetricExpression p d N C i) :=
    original_actual_tame_decoded_metric_coefficients p d N C i O F DD (fun j=>
      actualMetricExpression_coefficients_smooth p.κ (movingLaboratory p)
        (movingU p) (movingInv p) d N C (actualTameNativeReading j) O (ec j))
  have dataS (i : Fin 4×Fin 4) : ContDiffOn ℝ ∞ (actualMetricJetSlots h i) O :=
    fun x hx=>(sh x hx i.1 i.2).contDiffWithinAt
  have S (i : Fin 13) : ContDiffOn ℝ ∞ (fun x=>actualDecodedMaterialMetricTest p d N C h x i) O := by
    have A := (actualTameDecodedMetricExpression p d N C i).eval_smooth _ hO (eD i) dataS
    exact A.congr (fun x hx=>(original_actual_tame_decoded_metric_expression_exact p d N C h
      x (data x hx).gramRegular i).symm)
  intro q hq
  exact offset_smooth_from_rows (actualDecodedMaterialMetricTest p d N C h) q
    (fun i=>(S i q hq).contDiffAt (hO.mem_nhds hq))

#print axioms original_actual_computed_native_offset_regular_on
end SAQG.Sections.Gravity.MaterialGramConnection
