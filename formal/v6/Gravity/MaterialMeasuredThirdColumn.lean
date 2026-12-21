import Gravity.MaterialMeasuredRadialColumn
import Gravity.MaterialMeasuredBlockColumns
import Gravity.MaterialLiteralThirdControl

/-! The genuine compensated E₃ annihilates all six measured spatial
rows, using the actual recovered meridian/compact/phase columns. -/
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialTwelveRows (B0 SourceRange meridianVector phaseVector Vector)
open SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialExtrinsic (transported)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1500000

private theorem measured_spatial_readout_linear_add (c : ChartParameters) (y : ℝ)
    (V W : Tangent) :
    measuredQuietLoweredSpatial c y (V+W)=measuredQuietLoweredSpatial c y V+measuredQuietLoweredSpatial c y W := by
  funext i
  simp only [measuredQuietLoweredSpatial,Pi.add_apply,targetPair_add_left,mul_add]

private theorem measured_spatial_readout_linear_scale (c : ChartParameters) (y s : ℝ)
    (V : Tangent) :
    measuredQuietLoweredSpatial c y (s • V)=s • measuredQuietLoweredSpatial c y V := by
  funext i
  let m := manuscriptSpatialPairOrder i
  let P := secondForm (movingLaboratory c) (movingU c) (movingInv c)
    (quietNativeTangentDir m.1.succ) (quietNativeTangentDir m.2.succ) (materialRingPoint y,0)
  have h := (targetLowering c.κ P).map_smul s V
  change targetPair c.κ (s • V) P=s*targetPair c.κ V P at h
  change (-2:ℝ)*targetPair c.κ (s • V) P=s*((-2:ℝ)*targetPair c.κ V P)
  rw [h]
  ring

private theorem meridian_vector_resolves (p : Reference) (b f : ℝ) :
    meridianVector p b f=addV (smulV b (meridianVector p 1 0)) (smulV f (meridianVector p 0 1)) := by
  have hL : f*(-p.a*meridianFsRate)=-p.a*meridianFsRate*f := by ring
  have hT : f*(-meridianFsRate)=-meridianFsRate*f := by ring
  have hK : f*shearRate p.a p.b=shearRate p.a p.b*f := mul_comm _ _
  simp only [meridianVector,addV,smulV,smul_add,smul_smul,mul_zero,zero_mul,mul_one,add_zero,
    zero_add,zero_smul,smul_zero,hL,hT,hK]

theorem measured_quiet_whole_meridian_column_exact
    (p : Reference) (R b f : ℝ) (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧ 0≤1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p p.η))
      (movingU (physicalQuietParams p p.η)) (movingInv (physicalQuietParams p p.η))
      (materialRingPoint p.y,0)) :
    measuredQuietLoweredSpatial (physicalQuietParams p p.η) p.y
      (quietNativeToActual p.η p.y p.θ (meridianVector p b f))=meridianColumn p b f := by
  rw [meridian_vector_resolves p b f,literal_native_frame_add,literal_native_frame_smul,literal_native_frame_smul,
    measured_spatial_readout_linear_add,measured_spatial_readout_linear_scale,measured_spatial_readout_linear_scale,
    ←actual_radial_column_is_native,
    measured_quiet_radial_column_exact p R hp hR (fun u hu => (hT u hu).1) hF,
    measured_quiet_delta_f_column_exact p R hp hR hT hF]
  rw [meridianColumn_eq p 1 0 hp.dpos hp.radius,meridianColumn_eq p 0 1 hp.dpos hp.radius,
    meridianColumn_eq p b f hp.dpos hp.radius]
  funext i
  fin_cases i <;> simp <;> ring

theorem measured_actual_compensated_third_spatial_rows_zero
    (p : Reference) (R : ℝ) (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧ 0≤1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p p.η))
      (movingU (physicalQuietParams p p.η)) (movingInv (physicalQuietParams p p.η))
      (materialRingPoint p.y,0)) :
    measuredQuietLoweredSpatial (physicalQuietParams p p.η) p.y
      (quietNativeToActual p.η p.y p.θ (E3 p))=0 := by
  let c := physicalQuietParams p p.η
  have hC := measured_offblock_column_exact p hp hF (baseR0 p) (actual_base_R0_off p)
  dsimp only at hC
  rw [transported_base_R0] at hC
  have hcomp : quietNativeToActual p.η p.y p.θ (⟨0,0,0,0,0,R0 p⟩:Vector)=
      actualOffBlockColumn c (R0 p) := by
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [quietNativeToActual,actualOffBlockColumn,boostedTime,boostedLong]
    · rfl
  unfold E3 H0
  rw [literal_native_frame_add,literal_native_frame_add,literal_native_frame_smul,
    measured_spatial_readout_linear_add,measured_spatial_readout_linear_add,measured_spatial_readout_linear_scale,
    measured_quiet_whole_meridian_column_exact p R _ _ hp hR hT hF,hcomp,hC,
    measured_actual_phase_spatial_rows_zero p R hp hR hT hF,smul_zero,add_zero]
  exact H0_actual_spatial_null p hp

#print axioms measured_quiet_whole_meridian_column_exact
#print axioms measured_actual_compensated_third_spatial_rows_zero
end
end SAQG.Sections.Gravity.MaterialGramConnection
