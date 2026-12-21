import Gravity.MaterialActualMetricTestNativeDecode
import Gravity.MaterialActualAxialMarkLift

/-! The already checked actual all-ten metric lift is read by the
very same native mark and gets its real local axial compensation.
This is a local first-jet field result; not a fixed-boundary Jacobi
quotient or analytic global preparation construction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter
open scoped Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder

def actualPhysicalMarkVariation (p : ChartParameters)
    (z : ℝ→MovingInput×MovingInput) (V : ℝ→MovingInput) (y : ℝ) : ℝ :=
  covectorS (movingActualMark p) (z y) (V y)+
    covectorP (movingActualMark p) (z y) (deriv V y)

theorem original_actual_physical_mark_variation_add
    (p : ChartParameters) (z : ℝ→MovingInput×MovingInput)
    (V W : ℝ→MovingInput) (y : ℝ)
    (hV : DifferentiableAt ℝ V y) (hW : DifferentiableAt ℝ W y) :
    actualPhysicalMarkVariation p z (fun t=>V t+W t) y =
      actualPhysicalMarkVariation p z V y+actualPhysicalMarkVariation p z W y := by
  unfold actualPhysicalMarkVariation
  rw [(hV.hasDerivAt.fun_add hW.hasDerivAt).deriv,map_add,map_add]
  abel

/-- A single native offset represents the genuine metric right inverse;
the actual mark of its sum with the calculated axial compensator is
the arbitrary prescribed value. The equality of ambient tangent
vectors displays exactly which displacement carries the mark response. -/
theorem original_actual_decoded_same_metric_lift_compensates_mark
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C h : MovingInput→MaterialSmallMatrix)
    (z : ℝ→MovingInput×MovingInput) (Xt Xz : ℝ→MovingInput)
    (m : ℝ→ℝ) (y : ℝ)
    (hU : AnalyticAt ℝ (movingU p) (z y).1)
    (hN : ∀ j,skewTraceless (N (z y).1 j).2)
    (hD : (offsetDecodedMatrix p (z y).1).det≠0)
    (hne : ∀ᶠ t in 𝓝 y,actualMarkAxialDeterminant (movingActualMark p) z Xt Xz t≠0)
    (hP : DifferentiableAt ℝ (fun t=>covectorP (movingActualMark p) (z t)) y) :
    let V0 := fun t=>offsetDirection (actualDecodedMaterialMetricTest p d N C h (z t).1)
    let w := fun t=>m t-actualPhysicalMarkVariation p z V0 t
    let Ax := actualMarkAxialDisplacement (movingActualMark p) z Xt Xz w
    DifferentiableAt ℝ V0 y →
    DifferentiableAt ℝ Ax y →
    actualPhysicalMarkVariation p z (fun t=>V0 t+Ax t) y=m y ∧
    actualChartVelocity p (z y).1 (V0 y+Ax y)=
      actualMaterialLocalMetricTest p.κ (movingLaboratory p) (movingU p) (movingInv p)
        d N C h (z y).1 + actualChartVelocity p (z y).1 (Ax y) := by
  intro V0 w Ax hV hAx
  constructor
  · have P := (original_actual_axial_mark_compensation (movingActualMark p) z Xt Xz w y hne hP hAx).2
    have Q : actualPhysicalMarkVariation p z Ax y=w y := P
    rw [original_actual_physical_mark_variation_add p z V0 Ax y hV hAx,Q]
    change actualPhysicalMarkVariation p z V0 y + (m y-actualPhysicalMarkVariation p z V0 y)=m y
    abel
  · have D := original_actual_metric_test_decodes_in_same_mark_chart p d N C h (z y).1 hU hN hD
    have S := targetVelocity_add (movingLaboratory p) (movingU p) (movingInv p) (V0 y) (Ax y) (z y).1
    exact S.trans (congrArg (fun a : Tangent=>a+actualChartVelocity p (z y).1 (Ax y)) D)

#print axioms original_actual_physical_mark_variation_add
#print axioms original_actual_decoded_same_metric_lift_compensates_mark
end SAQG.Sections.Gravity.MaterialGramConnection
