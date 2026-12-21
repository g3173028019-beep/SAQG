import Foundation.WessZuminoSU3PivotCover

/-! Transport the first actual local homeomorphism by the verified
even cyclic SU(3) permutation. The two proven patch domains cover
the entire unit-column sphere. This provides explicit local products
without representing a long exact homotopy sequence as a field. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexConjugate
namespace SAQG.Foundation.WessZumino

abbrev SU3AltTotal := {U : Mat3 //
  U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧ su3LastColumn U ∈ su3AltPivotOpen}
abbrev SU3AltBase := {v : SU3Column // IsSU3UnitColumn v ∧ v ∈ su3AltPivotOpen}

def su3UncycleColumn (v : SU3Column) : SU3Column := ![v 2,v 0,v 1]

theorem su3Uncycle_cycle (v : SU3Column) :
    su3UncycleColumn (su3CycleColumn v) = v := by
  funext i
  fin_cases i <;> rfl

theorem su3Cycle_uncycle (v : SU3Column) :
    su3CycleColumn (su3UncycleColumn v) = v := by
  funext i
  fin_cases i <;> rfl

theorem su3UncycleColumn_unit (v : SU3Column) (hv : IsSU3UnitColumn v) :
    IsSU3UnitColumn (su3UncycleColumn v) := by
  change ‖v 2‖^2+‖v 0‖^2+‖v 1‖^2=1
  change ‖v 0‖^2+‖v 1‖^2+‖v 2‖^2=1 at hv
  linarith

noncomputable def su3UncycleColumnCLM : SU3Column →L[ℝ] SU3Column :=
  (show SU3Column →ₗ[ℝ] SU3Column from
    { toFun := su3UncycleColumn
      map_add' v w := by funext i; fin_cases i <;> rfl
      map_smul' c v := by funext i; fin_cases i <;> rfl }).toContinuousLinearMap

noncomputable def su3AltBaseToPivot : SU3AltBase ≃ₜ SU3PivotBase where
  toFun v := ⟨su3CycleColumn v.1,su3CycleColumn_unit v.1 v.2.1,v.2.2⟩
  invFun v := ⟨su3UncycleColumn v.1,su3UncycleColumn_unit v.1 v.2.1,by
    change su3CycleColumn (su3UncycleColumn v.1) ∈ su3PivotOpen
    rw [su3Cycle_uncycle]
    exact v.2.2⟩
  left_inv v := Subtype.ext (su3Uncycle_cycle v.1)
  right_inv v := Subtype.ext (su3Cycle_uncycle v.1)
  continuous_toFun := (su3CycleColumnCLM.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (su3UncycleColumnCLM.continuous.comp continuous_subtypeVal).subtype_mk _

theorem su3EvenCycle_lastColumn (U : Mat3) :
    su3LastColumn (su3EvenCycle * U) = su3CycleColumn (su3LastColumn U) := by
  rw [su3LastColumn_mul,su3EvenCycle_mulVec]

theorem su3EvenCycle_unitary_left : star su3EvenCycle * su3EvenCycle = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp su3EvenCycle_specialUnitary).1

theorem su3EvenCycle_unitary_right : su3EvenCycle * star su3EvenCycle = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp su3EvenCycle_specialUnitary).1

theorem su3EvenCycle_star_specialUnitary :
    star su3EvenCycle ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  (star (⟨su3EvenCycle,su3EvenCycle_specialUnitary⟩ : Matrix.specialUnitaryGroup (Fin 3) ℂ)).property

noncomputable def su3AltTotalToPivot : SU3AltTotal ≃ₜ SU3PivotTotal where
  toFun U := ⟨su3EvenCycle*U.1,mul_mem su3EvenCycle_specialUnitary U.2.1,by
    rw [su3EvenCycle_lastColumn]
    exact U.2.2⟩
  invFun U := ⟨star su3EvenCycle*U.1,mul_mem su3EvenCycle_star_specialUnitary U.2.1,by
    change su3CycleColumn (su3LastColumn (star su3EvenCycle*U.1)) ∈ su3PivotOpen
    rw [← su3EvenCycle_lastColumn,← mul_assoc,su3EvenCycle_unitary_right,one_mul]
    exact U.2.2⟩
  left_inv U := by
    apply Subtype.ext
    change star su3EvenCycle*(su3EvenCycle*U.1) = _
    rw [← mul_assoc,su3EvenCycle_unitary_left,one_mul]
  right_inv U := by
    apply Subtype.ext
    change su3EvenCycle*(star su3EvenCycle*U.1) = _
    rw [← mul_assoc,su3EvenCycle_unitary_right,one_mul]
  continuous_toFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _

noncomputable def su3AltPivotHomeomorph : SU3AltTotal ≃ₜ SU3AltBase × SU2BlockCoords :=
  su3AltTotalToPivot.trans (su3PivotHomeomorph.trans
    (su3AltBaseToPivot.symm.prodCongr (Homeomorph.refl SU2BlockCoords)))

theorem su3AltPivotHomeomorph_base (U : SU3AltTotal) :
    (su3AltPivotHomeomorph U).1.1 = su3LastColumn U.1 := by
  change su3UncycleColumn (su3LastColumn (su3EvenCycle * U.1)) = _
  rw [su3EvenCycle_lastColumn,su3Uncycle_cycle]

end SAQG.Foundation.WessZumino
