import Gravity.MaterialOffsetDecode
import Gravity.MaterialCKJetOrder
import Gravity.MaterialGramCurvature

/-! Finite extension-order data and matrix solve for the actual §9
Gram/mark acceleration rows. A nonzero determinant is kept explicit:
this is a CK-shaped coordinate equation, not a CK existence theorem. -/
open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

/-- When extending in s, every stored derivative has total order ≤2
and strictly less than two occurrences of s. Spatial index 2 is y. -/
structure LowerCKJet where
  point : MovingInput
  sRate : MovingInput
  spatialRate : Fin 3 → MovingInput
  spatialSecond : Fin 3 → Fin 3 → MovingInput
  mixedSecond : Fin 3 → MovingInput

def LowerCKJet.angular (j : LowerCKJet) : LowerAngularJet MovingInput :=
  ⟨j.point,j.spatialRate 2,j.spatialSecond 2 2,j.sRate,j.mixedSecond 2⟩

/-- These are the scalar prescribed data, not unknown second s-jets. -/
structure CKForcing where
  ds_gss : ℝ
  a : Fin 3 → ℝ
  da : Fin 3 → Fin 3 → ℝ
  dss_g : Fin 3 → Fin 3 → ℝ
  registerP : ℝ
  registerPY : ℝ
  completion : ℝ

def actualChartVelocity (p : ChartParameters) (q u : MovingInput) : Tangent :=
  targetVelocity (movingLaboratory p) (movingU p) (movingInv p) u q

def actualChartLowerSecond (p : ChartParameters) (q u v a : MovingInput) : Tangent :=
  actualChartVelocity p q a+
    secondForm (movingLaboratory p) (movingU p) (movingInv p) u v q

def actualLowerSpatial (p : ChartParameters) (j : LowerCKJet) (i k : Fin 3) : Tangent :=
  actualChartLowerSecond p j.point (j.spatialRate i) (j.spatialRate k) (j.spatialSecond i k)

def actualLowerMixed (p : ChartParameters) (j : LowerCKJet) (i : Fin 3) : Tangent :=
  actualChartLowerSecond p j.point j.sRate (j.spatialRate i) (j.mixedSecond i)

def lowerGramLeft (p : ChartParameters) (j : LowerCKJet) (A : Tangent) : Fin (4+6)→ℝ :=
  Fin.addCases (m:=4) (n:=6) (Fin.cases (targetPair p.κ A (actualChartVelocity p j.point j.sRate))
    (fun i => targetPair p.κ A (actualChartVelocity p j.point (j.spatialRate i))))
    (fun k : Fin 6 => 2*targetPair p.κ A
      (actualLowerSpatial p j (threeSpatialPairs k).1 (threeSpatialPairs k).2))

def lowerGramRight (p : ChartParameters) (j : LowerCKJet) (g : CKForcing) : Fin (4+6)→ℝ :=
  Fin.addCases (m:=4) (n:=6) (Fin.cases (g.ds_gss/2) g.a) (fun k : Fin 6 =>
    let i := (threeSpatialPairs k).1
    let l := (threeSpatialPairs k).2
    let V := actualChartVelocity p j.point j.sRate
    g.da i l+g.da l i-g.dss_g i l+2*targetPair p.κ (actualLowerMixed p j i) (actualLowerMixed p j l)+
      2*targetPair p.κ (targetCurvature V (actualChartVelocity p j.point (j.spatialRate i)) V)
        (actualChartVelocity p j.point (j.spatialRate l)))

/-- The remaining free measurement can be chosen as a genuine target
pairing with the source's third corrected normal. -/
def analyticCKMatrix (p : ChartParameters) (j : LowerCKJet) (completionVector : Tangent) :
    Matrix (Fin (10+3)) (Fin 13) ℝ :=
  Matrix.of fun i k =>
    let W := offsetBasis k
    let V := actualChartVelocity p j.point W
    Fin.addCases (m:=10) (n:=3) (lowerGramLeft p j V)
      ![covectorP (movingActualMark p) (j.point,j.spatialRate 2) W,
        localJetQ (movingActualMark p) j.angular W,
        targetPair p.κ V completionVector] i

/-- ∂y(PA_s) has already become the prescribed scalar derivative
registerPY; no angular derivative of the unknown acceleration remains. -/
def analyticCKRHS (p : ChartParameters) (j : LowerCKJet) (g : CKForcing) :
    Fin (10+3)→ℝ :=
  Fin.addCases (m:=10) (n:=3) (lowerGramRight p j g)
    ![g.registerP,-g.registerPY-
      localJetRemainder (movingActualMark p)
        (fun a : MovingInput×MovingInput => decodedConnectionCorrection p a.1 a.2) j.angular,
      g.completion]

def solvedCovariantCK (p : ChartParameters) (j : LowerCKJet) (g : CKForcing)
    (completionVector : Tangent) : FieldOffsets :=
  (analyticCKMatrix p j completionVector)⁻¹ *ᵥ analyticCKRHS p j g

theorem solved_CK_rows_exact (p : ChartParameters) (j : LowerCKJet) (g : CKForcing)
    (completionVector : Tangent) (hm : (analyticCKMatrix p j completionVector).det≠0) :
    analyticCKMatrix p j completionVector *ᵥ solvedCovariantCK p j g completionVector =
      analyticCKRHS p j g := by
  unfold solvedCovariantCK
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm),Matrix.one_mulVec]

/-- Convert the solved offset covariant coefficients to the ordinary
q_ss vector in the chart, using the genuine decoded connection correction. -/
def solvedOrdinaryCK (p : ChartParameters) (j : LowerCKJet) (g : CKForcing)
    (completionVector : Tangent) : MovingInput :=
  offsetDirection (solvedCovariantCK p j g completionVector)-
    decodedConnectionCorrection p j.point j.sRate

theorem solved_CK_coordinate_conversion (p : ChartParameters) (j : LowerCKJet) (g : CKForcing)
    (completionVector : Tangent)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point)
    (hD : (offsetDecodedMatrix p j.point).det≠0) :
    actualChartVelocity p j.point (solvedOrdinaryCK p j g completionVector)+
      secondForm (movingLaboratory p) (movingU p) (movingInv p) j.sRate j.sRate j.point=
    actualChartVelocity p j.point (offsetDirection (solvedCovariantCK p j g completionVector)) := by
  unfold actualChartVelocity solvedOrdinaryCK
  rw [← decoded_connection_correction_exact p j.point j.sRate h hD,
    ← targetVelocity_add,sub_add_cancel]

/-- It suffices to exhibit an invertible table of readings on lifted
native controls. The lift matrix does not need a separate rank assumption. -/
theorem actual_CK_det_of_native_readings (p : ChartParameters) (j : LowerCKJet)
    (completionVector : Tangent) (lift : Matrix (Fin 13) (Fin 13) ℝ)
    (hnative : (analyticCKMatrix p j completionVector*lift).det≠0) :
    (analyticCKMatrix p j completionVector).det≠0 := by
  rw [Matrix.det_mul] at hnative
  exact (mul_ne_zero_iff.mp hnative).1

#print axioms actual_CK_det_of_native_readings
#print axioms solved_CK_rows_exact
#print axioms solved_CK_coordinate_conversion

end
end SAQG.Sections.Gravity.MaterialGramConnection

