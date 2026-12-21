import Gravity.MaterialActualAxialMetricLie
import Gravity.MaterialActualMetricRightInverseSupport

/-! The exact actual ten-metric test can be augmented by a true
physical axial tangent. Its actual metric output is the prescribed
tensor plus the literal Lie derivative. This does not assert the
fixed-boundary lift or its existence on an arbitrary global history. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_material_smooth_response_add
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (h : AnalyticFieldAt F U Ui q) {A B : H→Tangent}
    (hA : DifferentiableMaterialTest A q) (hB : DifferentiableMaterialTest B q)
    (i j : H) :
    materialMetricVariation κ F U Ui (fun x=>A x+B x) i j q =
      materialMetricVariation κ F U Ui A i j q+materialMetricVariation κ F U Ui B i j q := by
  have hAB : DifferentiableMaterialTest (fun x=>A x+B x) q :=
    ⟨fun k=>(hA.1 k).add (hB.1 k),hA.2.add hB.2⟩
  have P (u v : H) :
      scalarPartial (fun x=>targetPair κ (A x+B x) (targetVelocity F U Ui u x)) v q =
      scalarPartial (fun x=>targetPair κ (A x) (targetVelocity F U Ui u x)) v q +
      scalarPartial (fun x=>targetPair κ (B x) (targetVelocity F U Ui u x)) v q := by
    have hXu := (targetVelocity_analytic h.lab h.compact h.inverse u).differentiableMaterialTest
    have a := actual_target_pair_differentiable κ hA hXu
    have b := actual_target_pair_differentiable κ hB hXu
    simp_rw [targetPair_add_left]
    unfold scalarPartial
    exact congrArg (fun E : H→L[ℝ]ℝ=>E v) (a.hasFDerivAt.fun_add b.hasFDerivAt).fderiv
  rw [original_actual_material_smooth_test_response κ h hAB,
    original_actual_material_smooth_test_response κ h hA,
    original_actual_material_smooth_test_response κ h hB,P,P,targetPair_add_left]
  ring

theorem original_actual_metric_lift_plus_axial_compensator
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hField : AnalyticFieldAt F U Ui q) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (C h : H→MaterialSmallMatrix) (ξ : H→Fin 4→ℝ)
    (hV : DifferentiableMaterialTest (actualMaterialLocalMetricTest κ F U Ui d N C h) q)
    (hξ : ∀ i,DifferentiableAt ℝ (fun x=>ξ x i) q)
    (hAx : DifferentiableMaterialTest (actualMaterialTangentField F U Ui d ξ) q)
    (hRead : ∀ i j,materialMetricVariation κ F U Ui
      (actualMaterialLocalMetricTest κ F U Ui d N C h) (d i) (d j) q=h q i j) :
    ∀ i j, materialMetricVariation κ F U Ui
      (fun x=>actualMaterialLocalMetricTest κ F U Ui d N C h x +
        actualMaterialTangentField F U Ui d ξ x) (d i) (d j) q =
      h q i j+actualMaterialLieMetric κ F U Ui d ξ i j q := by
  intro i j
  exact (original_actual_material_smooth_response_add κ hField hV hAx (d i) (d j)).trans
    (congrArg₂ (fun a b : ℝ=>a+b) (hRead i j)
      (original_actual_material_tangent_field_induces_lie κ hField d ξ hξ hAx i j))

#print axioms original_actual_material_smooth_response_add
#print axioms original_actual_metric_lift_plus_axial_compensator
end SAQG.Sections.Gravity.MaterialGramConnection
