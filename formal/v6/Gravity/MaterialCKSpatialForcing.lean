import Gravity.MaterialCKSpatialCompletions

/-! Original §9, first z and x stage actual covariant right-hand sides.
The mark's angular remainder uses the stage's own s=z or s=x lower jet.
The completed measurement is solved immediately; ordinary-coordinate
conversion uses the same decoded connection, not a separate force. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder

/-- Entries are the indicated derivatives of the prescribed metric and
the chosen scalar register derivative from the source, never unknown
second s-jet components. Indices refer to the common z,x,y frame. -/
structure SpatialStageForcing where
  ds_gss : ℝ
  a : Fin 3→ℝ
  da : Fin 3→Fin 3→ℝ
  dss_g : Fin 3→Fin 3→ℝ
  pRow : ℝ
  pRowY : ℝ

def spatialStageMarkJet (j : LowerCKJet) (s : Fin 3) : LowerAngularJet MovingInput :=
  ⟨j.point,j.spatialRate 2,j.spatialSecond 2 2,j.spatialRate s,j.spatialSecond 2 s⟩

theorem original_spatial_axis_uses_same_mark_Q (p : ChartParameters) (j : LowerCKJet) (s : Fin 3) :
    localJetQ (movingActualMark p) (spatialStageMarkJet j s)=
      localJetQ (movingActualMark p) j.angular := rfl

def spatialStageGramForcing (p : ChartParameters) (j : LowerCKJet) (g : SpatialStageForcing)
    (s i l : Fin 3) : ℝ :=
  let V := actualChartVelocity p j.point (j.spatialRate s)
  g.da i l + g.da l i - g.dss_g i l +
    2*targetPair p.κ (actualLowerSpatial p j s i) (actualLowerSpatial p j s l) +
    2*targetPair p.κ (targetCurvature V (actualChartVelocity p j.point (j.spatialRate i)) V)
      (actualChartVelocity p j.point (j.spatialRate l))

def spatialStageMarkForcing (p : ChartParameters) (j : LowerCKJet) (g : SpatialStageForcing)
    (s : Fin 3) : ℝ :=
  -g.pRowY-localJetRemainder (movingActualMark p)
    (fun a : MovingInput×MovingInput=>decodedConnectionCorrection p a.1 a.2)
    (spatialStageMarkJet j s)

def originalZStageRhs (p : ChartParameters) (j : LowerCKJet) (g : SpatialStageForcing) :
    Fin 5→ℝ :=
  ![g.ds_gss/2,g.a 2,spatialStageGramForcing p j g 0 2 2,g.pRow,spatialStageMarkForcing p j g 0]

def originalXStageRhs (p : ChartParameters) (j : LowerCKJet) (g : SpatialStageForcing) :
    Fin 8→ℝ :=
  ![g.ds_gss/2,g.a 0,g.a 2,spatialStageGramForcing p j g 1 0 0,
    spatialStageGramForcing p j g 1 0 2,spatialStageGramForcing p j g 1 2 2,
    g.pRow,spatialStageMarkForcing p j g 1]

def zStageCovariantCoordinates (p : ChartParameters) (j : LowerCKJet)
    (g : SpatialStageForcing) (N : Tangent) (c : Fin 8→ℝ) : FieldOffsets :=
  (originalZCompleted p j N)⁻¹ *ᵥ Fin.addCases (m:=5) (n:=8) (originalZStageRhs p j g) c

def xStageCovariantCoordinates (p : ChartParameters) (j : LowerCKJet)
    (g : SpatialStageForcing) (N : Tangent) (c : Fin 5→ℝ) : FieldOffsets :=
  (originalXCompleted p j N)⁻¹ *ᵥ Fin.addCases (m:=8) (n:=5) (originalXStageRhs p j g) c

theorem original_z_early_stage_prescribed_acceleration_rows
    (p : ChartParameters) (j : LowerCKJet) (g : SpatialStageForcing)
    (N : Tangent) (c : Fin 8→ℝ) (h : (analyticCKMatrix p j N).det≠0) (i : Fin 5) :
    originalZStageReadings p j (zStageCovariantCoordinates p j g N c) i=
      originalZStageRhs p j g i := by
  unfold zStageCovariantCoordinates
  rw [original_Z_solved_actual_stage_rows _ _ _ h,Fin.addCases_left]

theorem original_x_early_stage_prescribed_acceleration_rows
    (p : ChartParameters) (j : LowerCKJet) (g : SpatialStageForcing)
    (N : Tangent) (c : Fin 5→ℝ) (h : (analyticCKMatrix p j N).det≠0) (i : Fin 8) :
    originalXStageReadings p j (xStageCovariantCoordinates p j g N c) i=
      originalXStageRhs p j g i := by
  unfold xStageCovariantCoordinates
  rw [original_X_solved_actual_stage_rows _ _ _ h,Fin.addCases_left]

def spatialStageOrdinaryAcceleration (p : ChartParameters) (j : LowerCKJet)
    (s : Fin 3) (a : FieldOffsets) : MovingInput :=
  offsetDirection a-decodedConnectionCorrection p j.point (j.spatialRate s)

theorem original_spatial_stage_ordinary_correction
    (p : ChartParameters) (j : LowerCKJet) (s : Fin 3) (a : FieldOffsets)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point)
    (hD : (offsetDecodedMatrix p j.point).det≠0) :
    actualChartLowerSecond p j.point (j.spatialRate s) (j.spatialRate s)
      (spatialStageOrdinaryAcceleration p j s a)=actualChartVelocity p j.point (offsetDirection a) := by
  unfold actualChartLowerSecond actualChartVelocity spatialStageOrdinaryAcceleration
  rw [← decoded_connection_correction_exact p j.point (j.spatialRate s) h hD,
    ← targetVelocity_add, sub_add_cancel]

#print axioms original_spatial_axis_uses_same_mark_Q
#print axioms original_z_early_stage_prescribed_acceleration_rows
#print axioms original_x_early_stage_prescribed_acceleration_rows
#print axioms original_spatial_stage_ordinary_correction
end SAQG.Sections.Gravity.MaterialGramConnection
