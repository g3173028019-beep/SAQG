import Gravity.Section09HamiltonForwardTable
import Gravity.Section09HamiltonExternal

/-! Literal pair-valued readback for the cited Hamilton submersion
application. The physical metric and mark enter the same fixed cutoff;
both exterior slots are independent and neither requires division. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Matrix
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Hamilton09

def nativeHamiltonPairedOutput (p : ChartParameters) (a : HamiltonForwardSlot→ℝ) :
    MaterialSmallMatrix × ℝ :=
  (Matrix.of (fun i j=>nativeHamiltonForwardMetric p i j a),nativeHamiltonForwardMark p a)

def actualHamiltonPhysicalOutput (p : ChartParameters) (X ψ : MovingInput→MovingInput)
    (q : MovingInput) : MaterialSmallMatrix × ℝ :=
  (actualMaterialTensorPullback ψ originalMaterialSpacetimeDirections originalMaterialSpacetimeDual
    (actualHamiltonMetric p X) q,actualHamiltonMark p X q)

theorem original_Hamilton_finite_table_is_exact_filled_output
    (p : ChartParameters) (X ψ : MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (b : MovingInput→MaterialSmallMatrix) (c : MovingInput→ℝ) (q : MovingInput)
    (hX : DifferentiableAt ℝ X (ψ q))
    (hL : ∀ a,DifferentiableAt ℝ (fun x=>movingLaboratory p x a) (X (ψ q)))
    (hU : DifferentiableAt ℝ (movingU p) (X (ψ q))) :
    nativeHamiltonPairedOutput p (actualHamiltonFirstJet X ψ χ b c q)=
      filledOutput χ (actualHamiltonPhysicalOutput p X ψ) (fun y=>(b y,c y)) q := by
  apply Prod.ext
  · ext i j
    simpa only [nativeHamiltonPairedOutput,actualHamiltonPhysicalOutput,filledOutput,
      Prod.smul_mk,Prod.mk_add_mk,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      using original_Hamilton_metric_table_readback p X ψ χ b c q i j hX hL hU
  · simpa only [nativeHamiltonPairedOutput,actualHamiltonPhysicalOutput,filledOutput,
      Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
      using original_Hamilton_mark_table_readback p X ψ χ b c q

#print axioms original_Hamilton_finite_table_is_exact_filled_output
end SAQG.Sections.Gravity.MaterialGramConnection
