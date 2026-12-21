import Gravity.MaterialMeasuredSpatialOrder
import Gravity.MaterialCKPrincipalLinear
import Gravity.MaterialQuietTemporalRegistration

/-! Relate the exact measured quiet row order to the actual temporal
Cauchy matrix, with the same ordinary lower jet of the unperturbed
forward field. No rank or existence assumption is made. -/
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (SourceRange tangentReads)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1250000

def actualQuietCKJet (y : ℝ) : LowerCKJet :=
  ⟨(materialRingPoint y,0),nativeQuietDirection 1 0 0 0,
   fun i => quietNativeTangentDir i.succ,fun _ _ => 0,fun _ => 0⟩

/-- The manuscript spatial order is xx,yy,xy,zy,zz,zx; the actual
sequence used in the finite acceleration map is zz,xz,xx,zy,xy,yy. -/
def measuredToActualCKSpatial : Fin 6 ≃ Fin 6 where
  toFun := ![2,5,4,3,0,1]
  invFun := ![4,5,0,3,2,1]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private theorem chartVelocity_zero (c : ChartParameters) (q : MovingInput) :
    actualChartVelocity c q 0=0 := by
  apply Prod.ext
  · funext i
    exact map_zero _
  · change movingInv c q*fderiv ℝ (movingU c) q 0=0
    rw [map_zero,Matrix.mul_zero]

private theorem quiet_spatial_pair_positions (i : Fin 6) :
    threeSpatialPairs (measuredToActualCKSpatial i)=manuscriptSpatialPairOrder i ∨
      threeSpatialPairs (measuredToActualCKSpatial i)=(manuscriptSpatialPairOrder i).swap := by
  fin_cases i <;> decide

private theorem actual_quiet_ck_spatial_reading
    (c : ChartParameters) (y : ℝ) (A : Tangent) (i : Fin 6)
    (h : AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c) (materialRingPoint y,0)) :
    lowerGramLeft c (actualQuietCKJet y) A (Fin.natAdd 4 (measuredToActualCKSpatial i))=
      -measuredQuietLoweredSpatial c y A i := by
  simp only [lowerGramLeft,Fin.addCases_right,actualLowerSpatial,actualChartLowerSecond,
    actualQuietCKJet,chartVelocity_zero,zero_add,measuredQuietLoweredSpatial,neg_mul,neg_neg]
  obtain he|he := quiet_spatial_pair_positions i
  · rw [he]
  · rw [he]
    let p := manuscriptSpatialPairOrder i
    change 2*targetPair c.κ A (secondForm (movingLaboratory c) (movingU c) (movingInv c)
      (quietNativeTangentDir p.2.succ) (quietNativeTangentDir p.1.succ) (materialRingPoint y,0))=
      2*targetPair c.κ A (secondForm (movingLaboratory c) (movingU c) (movingInv c)
      (quietNativeTangentDir p.1.succ) (quietNativeTangentDir p.2.succ) (materialRingPoint y,0))
    rw [raised_connection_torsion_free h.lab h.compact h.inverse h.inverseOn
      (quietNativeTangentDir p.2.succ) (quietNativeTangentDir p.1.succ)]

theorem actual_quiet_ck_spatial_map_on_decoded_column
    (p : Reference) (η : ℝ) (hp : SourceRange p)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0))
    (N : Tangent) (col : NativeColumns) (i : Fin 6) :
    let c := physicalQuietParams p η
    let q : MovingInput := (materialRingPoint p.y,0)
    let W := quietNativeToActual η p.y p.θ (manuscriptNativeColumn p col)
    actualCKMap c (actualQuietCKJet p.y) N (decodedOffsetLift c q W)
      (Fin.castAdd 3 (Fin.natAdd 4 (measuredToActualCKSpatial i)))=
      -measuredQuietLoweredSpatial c p.y W i := by
  dsimp only
  rw [actual_CK_map_entries]
  simp only [Fin.addCases_left]
  have hD := manuscript_native_column_lifts p η hp hF col
  dsimp only at hD
  change lowerGramLeft (physicalQuietParams p η) (actualQuietCKJet p.y)
    (offsetTangentLinear (physicalQuietParams p η) (materialRingPoint p.y,0)
      (decodedOffsetLift (physicalQuietParams p η) (materialRingPoint p.y,0)
        (quietNativeToActual η p.y p.θ (manuscriptNativeColumn p col))))
      (Fin.natAdd 4 (measuredToActualCKSpatial i))=_
  rw [hD,actual_quiet_ck_spatial_reading _ _ _ _ hF]

#print axioms actual_quiet_ck_spatial_map_on_decoded_column
end
end SAQG.Sections.Gravity.MaterialGramConnection

