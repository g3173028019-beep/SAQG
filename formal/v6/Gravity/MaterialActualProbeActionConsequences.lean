import Gravity.MaterialActualNativeProbeJacobi

/-! Consequences of the verified three-channel first-jet interface:
actual first Fréchet variation and genuine on-shell fixed-boundary
forced lift. No retarded output operator is constructed here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.FixedBoundaryJacobi

variable {X Y G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup G] [Module ℝ G]
variable {F : X→Y} {x : X} {V : Submodule ℝ X} {W : Submodule ℝ Y}

theorem original_actual_registered_euler_pullback
    (D : NativeFixedBoundaryFirstJet F x V W G) (I : Y→ℝ)
    (hF : DifferentiableAt ℝ F x) (hI : DifferentiableAt ℝ I (F x)) (v : V) :
    fderiv ℝ (I ∘ F) x v=fderiv ℝ I (F x) (D.outputTangent v : Y) := by
  rw [(hI.hasFDerivAt.comp x hF.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,D.output_is_native]

theorem original_actual_registered_euler_null_of_invariant_path
    (D : NativeFixedBoundaryFirstJet F x V W G) (I : Y→ℝ)
    (dI : DifferentiableAt ℝ I (F x)) (ξ : G) (φ : ℝ→Y)
    (init : φ 0=F x) (jet : HasDerivAt φ (D.axialTangent ξ : Y) 0)
    (invariant : (fun t=>I (φ t))=ᶠ[𝓝 (0:ℝ)] (fun _=>I (F x))) :
    fderiv ℝ I (F x) (D.axialTangent ξ : Y)=0 := by
  have R := dI.hasFDerivAt.comp_hasDerivAt_of_eq 0 jet init.symm
  exact R.unique ((hasDerivAt_const (0:ℝ) (I (F x))).congr_of_eventuallyEq invariant)

theorem original_actual_registered_euler_recovered
    (D : NativeFixedBoundaryFirstJet F x V W G) (I : Y→ℝ)
    (hF : DifferentiableAt ℝ F x) (hI : DifferentiableAt ℝ I (F x))
    (Gauge : ∀ ξ,fderiv ℝ I (F x) (D.axialTangent ξ : Y)=0) (w : W) :
    fderiv ℝ (I ∘ F) x (D.nativeLift w : X)=fderiv ℝ I (F x) (w : Y) := by
  rw [original_actual_registered_euler_pullback D I hF hI (D.nativeLift w),
    D.native_decoded_metric_mark_probe,Submodule.coe_add,map_add,Gauge,add_zero]

theorem original_actual_registered_invisible_residual
    (D : NativeFixedBoundaryFirstJet F x V W G) (v : V) (η : G) :
    let w := D.outputTangent v-D.axialTangent η
    D.outputTangent (v-D.nativeLift w)=D.axialTangent (η-D.axialCorrection w) := by
  intro w
  rw [map_sub,D.native_decoded_metric_mark_probe,sub_add_eq_sub_sub]
  have hw : D.outputTangent v-w=D.axialTangent η := by
    dsimp only [w]
    abel
  rw [hw]
  exact (map_sub D.axialTangent η (D.axialCorrection w)).symm

theorem original_actual_registered_forced_Jacobi_lift
    (D : NativeFixedBoundaryFirstJet F x V W G)
    (F2 : ContDiff ℝ 2 F) (I : Y→ℝ) (I2 : ContDiff ℝ 2 I)
    (On : fderiv ℝ I (F x)=0) (Gauge : ∀ ξ,actualBoundaryJacobi I (F x) W (D.axialTangent ξ)=0)
    (s : W→ₗ[ℝ]ℝ) (u : W) (solves : actualBoundaryJacobi I (F x) W u=s) (v : V) :
    actualBoundaryJacobi (I ∘ F) x V (D.nativeLift u) v=s (D.outputTangent v) := by
  rw [original_fixed_boundary_Jacobi_exact_pullback D F2 I I2 On,
    D.native_decoded_metric_mark_probe,map_add,solves,Gauge,add_zero]

#print axioms original_actual_registered_euler_pullback
#print axioms original_actual_registered_euler_null_of_invariant_path
#print axioms original_actual_registered_euler_recovered
#print axioms original_actual_registered_invisible_residual
#print axioms original_actual_registered_forced_Jacobi_lift
end SAQG.Sections.Gravity.FixedBoundaryJacobi
