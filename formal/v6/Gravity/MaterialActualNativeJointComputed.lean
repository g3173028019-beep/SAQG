import Gravity.MaterialActualNativeJointCovectors
import Gravity.MaterialActualComputedCSmooth

/-! The physical collar's actual computed metric cofactor is decoded
in the same native offset chart used by the P/Q mark. This explicitly
discharges the metric response input to the coupled cancellation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set Filter Matrix
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)

def nativeComputedMissing (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (q : MovingInput) : MaterialSmallMatrix :=
  actualMaterialMissingArray p.κ (movingLaboratory p) (movingU p) (movingInv p) q d (N q)

def nativeComputedMetricOffset (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (h : MovingInput→MaterialSmallMatrix) (q : MovingInput) : MovingInput :=
  offsetDirection (actualDecodedMaterialMetricTest p d N (nativeComputedMissing p d N) h q)

/-- Actual local geometry and regular margins from the ten-equation
inverse. The kernel, the metric response and the pullback
cancellation are not fields of this input. -/
structure OriginalNativeAxialCollarData (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (q : MovingInput) : Prop where
  physical : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q
  normals : ∀ i,AnalyticTangent (fun x=>N x i) q
  gramRegular : ∀ᶠ x in 𝓝 q,
    (actualMaterialGramArray p.κ (movingLaboratory p) (movingU p) (movingInv p) d x).det≠0
  normal : ∀ᶠ x in 𝓝 q,∀ k i,
    targetPair p.κ (N x k) (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (d i) x)=0
  normalRank : ∀ᶠ x in 𝓝 q,
    (actualMaterialNineNormalMatrix p.κ (movingLaboratory p) (movingU p) (movingInv p) x d (N x)).det≠0
  span : ∃ c : Fin 4→Fin 4→Fin 4→ℝ,∃ a : Fin 4→Fin 4→Fin 9→ℝ,∀ i j,
      secondForm (movingLaboratory p) (movingU p) (movingInv p) (d i) (d j) q =
        (∑ k,c i j k • targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (d k) q)+
        (∑ k,a i j k • N q k)
  CRegular : ∀ᶠ x in 𝓝 q,(nativeComputedMissing p d N x).det≠0
  curlRegular :
    let Ω := actualMaterialDensityOmega d (nativeComputedMissing p d N)
      (actualMaterialRaisedSymbols p.κ (movingLaboratory p) (movingU p) (movingInv p) d)
    materialCurlSquare (d 0) (fun i=>d i.succ) (fun x=>Ω x 0) (fun i x=>Ω x i.succ) q≠0
  decoderRegular : ∀ᶠ x in 𝓝 q,(offsetDecodedMatrix p x).det≠0
  normalPhysical : ∀ᶠ x in 𝓝 q,∀ j,skewTraceless (N x j).2

private theorem original_actual_computed_native_decoded_germ
    (p : ChartParameters) (d : Fin 4→MovingInput) (N : MovingInput→Fin 9→Tangent)
    (H : MovingInput→MaterialSmallMatrix) (q : MovingInput)
    (A : OriginalNativeAxialCollarData p d N q) :
    nativeMaterialAmbientDirection p (nativeComputedMetricOffset p d N H)
      =ᶠ[𝓝 q] actualMaterialLocalMetricTest p.κ (movingLaboratory p) (movingU p)
        (movingInv p) d N (nativeComputedMissing p d N) H := by
  filter_upwards [A.physical.eventually,A.normalPhysical,A.decoderRegular] with x hx hn hd
  exact original_actual_metric_test_decodes_in_same_mark_chart p d N
    (nativeComputedMissing p d N) H x hx.compact hn hd

theorem original_actual_computed_native_axial_metric_response
    (p : ChartParameters) (d : Fin 4→MovingInput) (N : MovingInput→Fin 9→Tangent)
    (H : MovingInput→MaterialSmallMatrix) (q : MovingInput)
    (A : OriginalNativeAxialCollarData p d N q)
    (hH : MaterialSmoothRows H q) (sh : ∀ i j,H q i j=H q j i)
    (ξ : MovingInput→Fin 4→ℝ) (hξ : ∀ i,DifferentiableAt ℝ (fun x=>ξ x i) q)
    (hAx : DifferentiableMaterialTest
      (actualMaterialTangentField (movingLaboratory p) (movingU p) (movingInv p) d ξ) q)
    (i j : Fin 4) :
    materialMetricVariation p.κ (movingLaboratory p) (movingU p) (movingInv p)
      (nativeMaterialAmbientDirection p (fun x=>nativeComputedMetricOffset p d N H x+
        materialAxialVelocity d ξ x)) (d i) (d j) q =
      H q i j+actualMaterialLieMetric p.κ (movingLaboratory p) (movingU p) (movingInv p) d ξ i j q := by
  obtain ⟨c,a,span⟩ := A.span
  have R := original_actual_native_computed_cofactor_metric_right_inverse p.κ A.physical d N c a H
    A.normals hH sh A.gramRegular A.normal A.normalRank span A.CRegular A.curlRegular
  have g := original_actual_computed_native_decoded_germ p d N H q A
  have eqg := g.mono (fun x hx=>(original_actual_native_joint_ambient_split p d
    (nativeComputedMetricOffset p d N H) ξ x).trans
      (congrArg (fun a : Tangent=>a+
        actualMaterialTangentField (movingLaboratory p) (movingU p) (movingInv p) d ξ x) hx))
  rw [original_actual_metric_differential_germ p.κ (movingLaboratory p) (movingU p) (movingInv p)
    eqg (d i) (d j)]
  exact original_actual_metric_lift_plus_axial_compensator p.κ A.physical d N
    (nativeComputedMissing p d N) H ξ
    ⟨fun a=>(R.1.1 a).differentiableAt (by simp),R.1.2.differentiableAt (by simp)⟩
    hξ hAx R.2 i j

#print axioms original_actual_computed_native_axial_metric_response
end SAQG.Sections.Gravity.MaterialGramConnection
