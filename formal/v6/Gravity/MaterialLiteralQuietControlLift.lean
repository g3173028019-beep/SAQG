import Gravity.MaterialLiteralYYRow
import Gravity.MaterialQuietRegistrationControls
import Gravity.MaterialCKPrincipalLinear

/-! Full literal offset tangent in the quiet ring source frame.
The compact comparison is an equality of matrices, not an equality of
norms alone, and identifies the measured controls with their lifted
physical ambient vectors. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1300000

theorem actual_quiet_equator_offset_body (p : ChartParameters) (y : ℝ)
    (v : FieldOffsets)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (materialRingPoint y,0)) :
    (offsetTangentLinear p (materialRingPoint y,0) v).2=
      GInv 0 p.θ 0*(offFromOffsets v+v 9 • T0 p.κ+
        EulerRight 0 p.θ (p.k*v 10+v 12) (v 11) (p.k*v 10-v 12))*G 0 p.θ 0 := by
  let q := materialRingPoint y
  let dU := opVelocity (fun t => movingU p (quietOffsets q v t)) 0
  let B := G 0 p.θ 0
  let I := GInv 0 p.θ 0
  have hD' := h.compact.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quietOffsets_derivative q v) (by simp [quietOffsets,q])
  have hD : dU=fderiv ℝ (movingU p) (q,0) (offsetDirection v) := hD'.deriv
  have hy : cy (q,0)=y := rfl
  have hz : quietZbar p q=0 := by
    simp [quietZbar,axialSource,q,materialRingPoint,cx,cz,f,Z]
  have hZ : quietZc p q=0 := by
    simp [quietZc,centralSource,q,materialRingPoint,cx,f,Z]
  have hR := actual_quiet_rotated_compact_offset p q v
  rw [referenceRotatedLeft,quietBlockRate,hy,hz,hZ] at hR
  simp only [neg_zero,mul_zero,add_zero,sub_zero,E_zero,Matrix.one_mul,Matrix.mul_one,Ad] at hR
  have hR' : P0Inverse y*dU*I=offFromOffsets v+v 9 • T0 p.κ+
      EulerRight 0 p.θ (p.k*v 10+v 12) (v 11) (p.k*v 10-v 12) := by
    simpa only [add_assoc,dU,I] using hR
  have hI : movingInv p (q,0)=I*P0Inverse y := by
    have H : movingInv p (q,0)*P0 y=I := literal_quiet_middle_inverse p y
    calc
      movingInv p (q,0)=(movingInv p (q,0)*P0 y)*P0Inverse y := by
        rw [Matrix.mul_assoc,(actual_inverse y).2,Matrix.mul_one]
      _=_ := by rw [H]
  have hC : I*B=1 := mul_eq_one_comm.mp (G_inverse 0 p.θ 0)
  change movingInv p (q,0)*fderiv ℝ (movingU p) (q,0) (offsetDirection v)=_
  change _ = I*(offFromOffsets v+v 9 • T0 p.κ+
    EulerRight 0 p.θ (p.k*v 10+v 12) (v 11) (p.k*v 10-v 12))*B
  rw [← hD,hI,←hR']
  simp only [Matrix.mul_assoc,hC,Matrix.mul_one]

theorem actual_quiet_equator_full_offset (p : ChartParameters) (y : ℝ)
    (v : FieldOffsets)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (materialRingPoint y,0)) :
    offsetTangentLinear p (materialRingPoint y,0) v=
      (quietLaboratoryRate p (materialRingPoint y) v,
       GInv 0 p.θ 0*(offFromOffsets v+v 9 • T0 p.κ+
        EulerRight 0 p.θ (p.k*v 10+v 12) (v 11) (p.k*v 10-v 12))*G 0 p.θ 0) := by
  apply Prod.ext
  · exact actual_quiet_lab_offset_tangent p (materialRingPoint y) v h
  · exact actual_quiet_equator_offset_body p y v h

#print axioms actual_quiet_equator_full_offset
end
end SAQG.Sections.Gravity.MaterialGramConnection

