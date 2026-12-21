import Gravity.MaterialCKSpatialForcing

/-! Only permitted ordinary lower jets enter the earlier Cauchy stages.
The slots corresponding to unknown q_zz (z-stage) or q_xx (x-stage)
are deliberately filled by their fixed reference projections, not by
unknown solution accelerations. This is the actual distinction between
physical equations and completion equations in original §9. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart

structure ZCauchyKnown where
  point : MovingInput
  vz : MovingInput
  vy : MovingInput
  dyy : MovingInput
  dzy : MovingInput
  dyz : MovingInput

structure XCauchyKnown where
  point : MovingInput
  vz : MovingInput
  vx : MovingInput
  vy : MovingInput
  dzz : MovingInput
  dzy : MovingInput
  dyz : MovingInput
  dyy : MovingInput
  dxz : MovingInput
  dzx : MovingInput
  dxy : MovingInput
  dyx : MovingInput

/-- All unmeasured z-stage rows use the supplied independent *reference*
entries. In particular spatial slot (0,0) is not a free solution jet. -/
def packZCauchyKnown (r : LowerCKJet) (q : ZCauchyKnown) : LowerCKJet :=
  ⟨q.point,r.sRate,![q.vz,r.spatialRate 1,q.vy],
    ![![r.spatialSecond 0 0,r.spatialSecond 0 1,q.dzy],
      ![r.spatialSecond 1 0,r.spatialSecond 1 1,r.spatialSecond 1 2],
      ![q.dyz,r.spatialSecond 2 1,q.dyy]],r.mixedSecond⟩

/-- Both z and y now are genuine prior directions. The (1,1) slot
still belongs solely to the quiet/reference completion. -/
def packXCauchyKnown (r : LowerCKJet) (q : XCauchyKnown) : LowerCKJet :=
  ⟨q.point,r.sRate,![q.vz,q.vx,q.vy],
    ![![q.dzz,q.dzx,q.dzy],
      ![q.dxz,r.spatialSecond 1 1,q.dxy],
      ![q.dyz,q.dyx,q.dyy]],r.mixedSecond⟩

theorem original_z_x_completed_second_s_slots_are_reference
    (r : LowerCKJet) (z : ZCauchyKnown) (x : XCauchyKnown) :
    (packZCauchyKnown r z).spatialSecond 0 0=r.spatialSecond 0 0 ∧
    (packXCauchyKnown r x).spatialSecond 1 1=r.spatialSecond 1 1 := ⟨rfl,rfl⟩

/-- Changing the completion data does not change the actual five and
eight physical scalar functionals on a fixed lower jet. -/
theorem original_z_x_physical_rows_ignore_reference_fill
    (p : ChartParameters) (r₁ r₂ : LowerCKJet) (z : ZCauchyKnown) (x : XCauchyKnown)
    (A : FieldOffsets) :
    originalZStageReadings p (packZCauchyKnown r₁ z) A=
      originalZStageReadings p (packZCauchyKnown r₂ z) A ∧
    originalXStageReadings p (packXCauchyKnown r₁ x) A=
      originalXStageReadings p (packXCauchyKnown r₂ x) A := by
  constructor
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

theorem original_z_x_physical_forcing_ignores_reference_fill
    (p : ChartParameters) (r₁ r₂ : LowerCKJet) (z : ZCauchyKnown) (x : XCauchyKnown)
    (g : SpatialStageForcing) :
    originalZStageRhs p (packZCauchyKnown r₁ z) g=originalZStageRhs p (packZCauchyKnown r₂ z) g ∧
    originalXStageRhs p (packXCauchyKnown r₁ x) g=originalXStageRhs p (packXCauchyKnown r₂ x) g := by
  constructor
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

def originalZOrdinaryLowerOnly (p : ChartParameters) (r : LowerCKJet) (q : ZCauchyKnown)
    (g : SpatialStageForcing) (N : Tangent) (completion : Fin 8→ℝ) : MovingInput :=
  spatialStageOrdinaryAcceleration p (packZCauchyKnown r q) 0
    (zStageCovariantCoordinates p (packZCauchyKnown r q) g N completion)

def originalXOrdinaryLowerOnly (p : ChartParameters) (r : LowerCKJet) (q : XCauchyKnown)
    (g : SpatialStageForcing) (N : Tangent) (completion : Fin 5→ℝ) : MovingInput :=
  spatialStageOrdinaryAcceleration p (packXCauchyKnown r q) 1
    (xStageCovariantCoordinates p (packXCauchyKnown r q) g N completion)

#print axioms original_z_x_completed_second_s_slots_are_reference
#print axioms original_z_x_physical_rows_ignore_reference_fill
#print axioms original_z_x_physical_forcing_ignores_reference_fill
end SAQG.Sections.Gravity.MaterialGramConnection
