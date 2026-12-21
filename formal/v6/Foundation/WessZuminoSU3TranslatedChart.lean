import Foundation.WessZuminoSU3FiberChart

/-! Global chart on the complete complement of *any* prescribed
last column, by the genuine SU(3) left translation. No subset
smaller than the actual punctured sphere is selected. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

abbrev SU3AvoidsColumn (v : SU3Column) :=
  {U : Mat3 // U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧ su3LastColumn U ≠ v}

theorem su3TranslatedChart_inverse_avoids (P : Mat3)
    (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (U : SU3PoleTotal) :
    su3LastColumn (P*U.1) ≠ su3LastColumn P := by
  intro he
  have hL : star P*P = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hP).1
  have h := congrArg (fun v => (star P).mulVec v) he
  rw [← su3LastColumn_mul,← su3LastColumn_mul,← mul_assoc,hL,one_mul,su3LastColumn_one] at h
  exact ((su3PoleOpen_iff_not_north _ (su3LastColumn_unit U.1 U.2.1)).mp U.2.2) h

noncomputable def su3NormalizePole
    (P : Mat3) (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    SU3AvoidsColumn (su3LastColumn P) ≃ₜ SU3PoleTotal where
  toFun U := ⟨star P*U.1,(su3Translate_to_pole_open P U.1 hP U.2.1 U.2.2).1,
    (su3Translate_to_pole_open P U.1 hP U.2.1 U.2.2).2⟩
  invFun U := ⟨P*U.1,mul_mem hP U.2.1,su3TranslatedChart_inverse_avoids P hP U⟩
  left_inv U := by
    apply Subtype.ext
    change P*(star P*U.1) = U.1
    rw [← mul_assoc, Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hP).1,
      one_mul]
  right_inv U := by
    apply Subtype.ext
    change star P*(P*U.1) = U.1
    rw [← mul_assoc, Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hP).1,
      one_mul]
  continuous_toFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _

noncomputable def su3TranslatedPoleHomeomorph
    (P : Mat3) (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    SU3AvoidsColumn (su3LastColumn P) ≃ₜ Real5 × SU2BlockCoords :=
  (su3NormalizePole P hP).trans su3PoleHomeomorph

theorem su3TranslatedPoleHomeomorph_base
    (P : Mat3) (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (U : SU3AvoidsColumn (su3LastColumn P)) :
    (su3TranslatedPoleHomeomorph P hP U).1 = su3Stereo (su3LastColumn (star P*U.1)) := rfl

theorem su3AvoidedColumn_exists_chart (v : SU3Column) (hv : IsSU3UnitColumn v) :
    Nonempty (SU3AvoidsColumn v ≃ₜ Real5 × SU2BlockCoords) := by
  obtain ⟨P,hP,eq⟩ := su3LastColumn_surjective_unit v hv
  rw [← eq]
  exact ⟨su3TranslatedPoleHomeomorph P hP⟩

end SAQG.Foundation.WessZumino
