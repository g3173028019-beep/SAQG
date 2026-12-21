import Gravity.MaterialCKPrincipalLinear

/-! Original §9 (2693–2726): on a common lower spatial jet, the genuine
early z and x Cauchy rows are subsets of the full actual row map.
Keep the unused independent native reference projections to complete
each table. This consumes, but does not re-prove, the full quiet rank.
Actual rank away from the quiet family needs actual lower-jet continuity
and the preceding Cauchy histories, not this finite comparison. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 830000
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder

/-- Quiet temporal ordering t,z,x,y, zz,xz,xx,zy,xy,yy, P,Q,E3.
The first five rows are now z,y,yy,P,Q. -/
def originalZRowOrder : Equiv.Perm (Fin 13) where
  toFun := ![1,3,9,10,11,0,2,4,5,6,7,8,12]
  invFun := ![5,0,6,1,7,8,9,10,11,2,3,4,12]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

/-- The first eight rows are now x,z,y,zz,zy,yy,P,Q. -/
def originalXRowOrder : Equiv.Perm (Fin 13) where
  toFun := ![2,1,3,4,7,9,10,11,0,5,6,8,12]
  invFun := ![8,1,0,2,3,9,10,4,11,5,6,7,12]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

def originalZCompleted (p : ChartParameters) (j : LowerCKJet) (N : Tangent) :
    Matrix (Fin 13) (Fin 13) ℝ :=
  (analyticCKMatrix p j N).submatrix originalZRowOrder id

def originalXCompleted (p : ChartParameters) (j : LowerCKJet) (N : Tangent) :
    Matrix (Fin 13) (Fin 13) ℝ :=
  (analyticCKMatrix p j N).submatrix originalXRowOrder id

/-- Written in the actual prefix stage order, with the lifted physical
direction z first and the sole earlier variable y second. Only the
common y data are used for P,Q; Q does not depend on a later velocity. -/
def originalZStageReadings (p : ChartParameters) (j : LowerCKJet) (A : FieldOffsets) :
    Fin 5→ℝ :=
  let U := offsetDirection A
  let V := actualChartVelocity p j.point U
  ![targetPair p.κ V (actualChartVelocity p j.point (j.spatialRate 0)),
    targetPair p.κ V (actualChartVelocity p j.point (j.spatialRate 2)),
    2*targetPair p.κ V (actualLowerSpatial p j 2 2),
    covectorP (movingActualMark p) (j.point,j.spatialRate 2) U,
    localJetQ (movingActualMark p) j.angular U]

/-- The x stage adds actual z and y transverse lower second derivatives,
not dummy rows standing in for those derivatives. -/
def originalXStageReadings (p : ChartParameters) (j : LowerCKJet) (A : FieldOffsets) :
    Fin 8→ℝ :=
  let U := offsetDirection A
  let V := actualChartVelocity p j.point U
  ![targetPair p.κ V (actualChartVelocity p j.point (j.spatialRate 1)),
    targetPair p.κ V (actualChartVelocity p j.point (j.spatialRate 0)),
    targetPair p.κ V (actualChartVelocity p j.point (j.spatialRate 2)),
    2*targetPair p.κ V (actualLowerSpatial p j 0 0),
    2*targetPair p.κ V (actualLowerSpatial p j 0 2),
    2*targetPair p.κ V (actualLowerSpatial p j 2 2),
    covectorP (movingActualMark p) (j.point,j.spatialRate 2) U,
    localJetQ (movingActualMark p) j.angular U]

theorem original_Z_completed_has_genuine_stage_rows
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (A : FieldOffsets) (i : Fin 5) :
    (originalZCompleted p j N *ᵥ A) (Fin.castAdd 8 i)=originalZStageReadings p j A i := by
  have hm : analyticCKMatrix p j N *ᵥ A=actualCKMap p j N A := by
    rw [←actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec]
  change (analyticCKMatrix p j N *ᵥ A) (originalZRowOrder (Fin.castAdd 8 i))=_
  rw [hm,actual_CK_map_entries]
  fin_cases i <;> rfl

theorem original_X_completed_has_genuine_stage_rows
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (A : FieldOffsets) (i : Fin 8) :
    (originalXCompleted p j N *ᵥ A) (Fin.castAdd 5 i)=originalXStageReadings p j A i := by
  have hm : analyticCKMatrix p j N *ᵥ A=actualCKMap p j N A := by
    rw [←actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec]
  change (analyticCKMatrix p j N *ᵥ A) (originalXRowOrder (Fin.castAdd 5 i))=_
  rw [hm,actual_CK_map_entries]
  fin_cases i <;> rfl

theorem original_spatial_stage_completions_nonsingular
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (h : (analyticCKMatrix p j N).det≠0) :
    (originalZCompleted p j N).det≠0 ∧ (originalXCompleted p j N).det≠0 := by
  have hp (e : Equiv.Perm (Fin 13)) : ((analyticCKMatrix p j N).submatrix e id).det≠0 := by
    have ha := Matrix.abs_det_submatrix_equiv_equiv e (Equiv.refl (Fin 13)) (analyticCKMatrix p j N)
    change |((analyticCKMatrix p j N).submatrix e id).det|=|(analyticCKMatrix p j N).det| at ha
    intro hz
    rw [hz,abs_zero] at ha
    exact h (abs_eq_zero.mp ha.symm)
  exact ⟨hp originalZRowOrder,hp originalXRowOrder⟩

/-- The z stage has an exact linear accelerator response for arbitrary
completed forcing. This does not construct the spatial history. -/
theorem original_Z_solved_actual_stage_rows
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (h : (analyticCKMatrix p j N).det≠0) (r : Fin 13→ℝ) (i : Fin 5) :
    originalZStageReadings p j ((originalZCompleted p j N)⁻¹ *ᵥ r) i=r (Fin.castAdd 8 i) := by
  rw [←original_Z_completed_has_genuine_stage_rows p j N,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (original_spatial_stage_completions_nonsingular p j N h).1),
    Matrix.one_mulVec]

theorem original_X_solved_actual_stage_rows
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (h : (analyticCKMatrix p j N).det≠0) (r : Fin 13→ℝ) (i : Fin 8) :
    originalXStageReadings p j ((originalXCompleted p j N)⁻¹ *ᵥ r) i=r (Fin.castAdd 5 i) := by
  rw [←original_X_completed_has_genuine_stage_rows p j N,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (original_spatial_stage_completions_nonsingular p j N h).2),
    Matrix.one_mulVec]

#print axioms original_Z_completed_has_genuine_stage_rows
#print axioms original_X_completed_has_genuine_stage_rows
#print axioms original_spatial_stage_completions_nonsingular
#print axioms original_Z_solved_actual_stage_rows
#print axioms original_X_solved_actual_stage_rows
end SAQG.Sections.Gravity.MaterialGramConnection
