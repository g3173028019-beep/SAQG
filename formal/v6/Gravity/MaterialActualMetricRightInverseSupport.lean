import Gravity.MaterialActualMetricRightInverse
import Gravity.MaterialActualGeometricLiftSupport

/-! The exact local off-shell metric test does not enlarge the support
of the input tensor. No nonzero-rank premise outside that support. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
open Matrix Filter Set
open scoped Topology BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def actualMaterialLocalMetricTest
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (C h : H→MaterialSmallMatrix) : H→Tangent :=
  let Γ := actualMaterialRaisedSymbols κ F U Ui d
  let f := actualMaterialPrescribedHalfTrace C h
  let X := actualMaterialScalarLift d C Γ f
  let ξ := actualMaterialRaisedTangent κ F U Ui d X
  actualMaterialGeometricDisplacement κ F U Ui d N ξ h

omit [NormedSpace ℝ H] in
private theorem halfTraceSupport (C h : H→MaterialSmallMatrix) :
    tsupport (actualMaterialPrescribedHalfTrace C h) ⊆ tsupport h := by
  intro q hq
  by_contra neq
  have zz : h=ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp neq
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hq
  filter_upwards [zz] with x hx
  change h x=0 at hx
  change actualMaterialPrescribedHalfTrace C h x=0
  unfold actualMaterialPrescribedHalfTrace
  rw [hx]
  simp

/-- The same explicit right-inverse displacement (not just its
intermediate current) preserves closed support. -/
theorem original_actual_material_local_metric_test_support
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (C h : H→MaterialSmallMatrix) :
    tsupport (actualMaterialLocalMetricTest κ F U Ui d N C h) ⊆ tsupport h := by
  let Γ := actualMaterialRaisedSymbols κ F U Ui d
  let f := actualMaterialPrescribedHalfTrace C h
  let X := actualMaterialScalarLift d C Γ f
  let ξ := actualMaterialRaisedTangent κ F U Ui d X
  intro q hq
  by_contra hbad
  have hf : q ∉ tsupport f := fun z=>hbad (halfTraceSupport C h z)
  have Xj (i : Fin 4) : (fun x=>X x i) =ᶠ[𝓝 q] (fun _=>0) :=
    notMem_tsupport_iff_eventuallyEq.mp
      (fun z=>hf (original_actual_material_scalar_lift_support d C Γ f i z))
  have X0 : X=ᶠ[𝓝 q] 0 := by
    filter_upwards [eventually_all.2 Xj] with x ex
    exact funext ex
  have ξ0 : ξ=ᶠ[𝓝 q] 0 := by
    filter_upwards [X0] with x ex
    change (actualMaterialGramArray κ F U Ui d x)⁻¹ *ᵥ X x=0
    change X x=0 at ex
    rw [ex,mulVec_zero]
  have h0 : h=ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hbad
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    (original_actual_material_geometric_lift_zero_germ κ F U Ui d N ξ h q h0 ξ0)) hq

theorem original_actual_material_local_metric_test_compact_support
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (C h : H→MaterialSmallMatrix) (hc : HasCompactSupport h) :
    HasCompactSupport (actualMaterialLocalMetricTest κ F U Ui d N C h) :=
  hc.of_isClosed_subset (isClosed_tsupport _)
    (original_actual_material_local_metric_test_support κ F U Ui d N C h)

#print axioms original_actual_material_local_metric_test_support
#print axioms original_actual_material_local_metric_test_compact_support
end SAQG.Sections.Gravity.MaterialGramConnection
