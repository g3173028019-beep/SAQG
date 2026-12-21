import Gravity.MaterialCKFiniteNormalForm

/-! The finite principal table really represents the actual linear
Gram/registration readout on every offset vector, not only the columns.
Its inverse therefore solves the literal scalar equations. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 900000

private theorem targetPair_scale_left (κ c : ℝ) (V W : Tangent) :
    targetPair κ (c • V) W=c*targetPair κ V W := by
  change laboratoryPair (c • V.1) W.1+pair κ (c • V.2) W.2=_
  rw [pair_smul_left]
  simp only [targetPair,laboratoryPair,Pi.smul_apply,smul_eq_mul]
  ring

def targetLowering (κ : ℝ) (W : Tangent) : Tangent→ₗ[ℝ]ℝ where
  toFun V := targetPair κ V W
  map_add' X Y := targetPair_add_left κ X Y W
  map_smul' c X := targetPair_scale_left κ c X W

def offsetInclusion : FieldOffsets→ₗ[ℝ]MovingInput where
  toFun := offsetDirection
  map_add' u v := by
    apply Prod.ext
    · exact (zero_add (0:Spacetime)).symm
    · rfl
  map_smul' c v := by
    apply Prod.ext
    · exact (smul_zero c).symm
    · rfl

def actualCKRow (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (i : Fin (10+3)) : FieldOffsets→ₗ[ℝ]ℝ :=
  let inner := fun W => (targetLowering p.κ W).comp (offsetTangentLinear p j.point)
  Fin.addCases (m:=10) (n:=3)
    (fun i => Fin.addCases (m:=4) (n:=6)
      (Fin.cases (inner (actualChartVelocity p j.point j.sRate))
        (fun k => inner (actualChartVelocity p j.point (j.spatialRate k))))
      (fun k => (2:ℝ) • inner
        (actualLowerSpatial p j (threeSpatialPairs k).1 (threeSpatialPairs k).2)) i)
    ![((covectorP (movingActualMark p) (j.point,j.spatialRate 2)).toLinearMap).comp offsetInclusion,
      ((localJetQ (movingActualMark p) j.angular).toLinearMap).comp offsetInclusion,
      inner N] i

def actualCKMap (p : ChartParameters) (j : LowerCKJet) (N : Tangent) :
    FieldOffsets→ₗ[ℝ](Fin (10+3)→ℝ) where
  toFun v i := actualCKRow p j N i v
  map_add' a b := funext fun i => (actualCKRow p j N i).map_add a b
  map_smul' a b := funext fun i => (actualCKRow p j N i).map_smul a b

theorem actual_CK_map_entries (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (v : FieldOffsets) (i : Fin (10+3)) :
    actualCKMap p j N v i =
      Fin.addCases (m:=10) (n:=3) (lowerGramLeft p j (actualChartVelocity p j.point (offsetDirection v)))
        ![covectorP (movingActualMark p) (j.point,j.spatialRate 2) (offsetDirection v),
          localJetQ (movingActualMark p) j.angular (offsetDirection v),
          targetPair p.κ (actualChartVelocity p j.point (offsetDirection v)) N] i := by
  induction i using Fin.addCases (m:=10) (n:=3) with
  | left i =>
    induction i using Fin.addCases (m:=4) (n:=6) with
    | left i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ k =>
        simp [actualCKMap,actualCKRow,lowerGramLeft,targetLowering,
          offsetTangentLinear,actualChartVelocity]
    | right i =>
      simp [actualCKMap,actualCKRow,lowerGramLeft,targetLowering,
        offsetTangentLinear,actualChartVelocity]
  | right i => fin_cases i <;> rfl

private theorem actual_offset_basis_eq (k : Fin 13) : offsetBasis k=offsetDirection (Pi.single k 1) := by
  apply Prod.ext
  · rfl
  · funext i
    by_cases h : i=k
    · subst i
      simp [offsetBasis,offsetDirection]
    · simp [offsetBasis,offsetDirection,h]

theorem actual_CK_matrix_represents_readout (p : ChartParameters) (j : LowerCKJet) (N : Tangent) :
    LinearMap.toMatrix' (actualCKMap p j N)=analyticCKMatrix p j N := by
  ext i k
  rw [LinearMap.toMatrix'_apply,actual_CK_map_entries]
  simp only [analyticCKMatrix,Matrix.of_apply,actual_offset_basis_eq]

theorem solved_literal_CK_rows (p : ChartParameters) (j : LowerCKJet) (g : CKForcing)
    (N : Tangent) (hA : (analyticCKMatrix p j N).det≠0) :
    actualCKMap p j N (solvedCovariantCK p j g N)=analyticCKRHS p j g := by
  rw [←LinearMap.toMatrix'_mulVec,actual_CK_matrix_represents_readout]
  exact solved_CK_rows_exact p j g N hA

#print axioms actual_CK_matrix_represents_readout
#print axioms solved_literal_CK_rows
end
end SAQG.Sections.Gravity.MaterialGramConnection

