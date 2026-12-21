import Foundation.WessZuminoSU3Stereographic
import Foundation.WessZuminoSU3PivotCover

/-! Actual matrix deformation of a punctured last-column space to
the true SU(2) fiber. The same formula conjugates/left-translates
to any omitted column. No homology, integration, or singular-cycle
comparison is supplied by the algebraic endpoint identities. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

noncomputable def su3StereoContract (t : ℝ) (v : SU3Column) : SU3Column :=
  su3StereoInv ((1-t) • su3Stereo v)

theorem su3StereoContract_zero (v : SU3Column) (hV : IsSU3UnitColumn v) (hp : v ∈ su3PoleOpen) :
    su3StereoContract 0 v = v := by
  simp only [su3StereoContract,sub_zero,one_smul]
  exact su3StereoInv_stereo v hV hp

theorem su3StereoContract_one (v : SU3Column) : su3StereoContract 1 v = -su3North := by
  simp only [su3StereoContract,sub_self,zero_smul,su3StereoInv_zero]

theorem su3StereoContract_south (t : ℝ) : su3StereoContract t (-su3North) = -su3North := by
  rw [su3StereoContract,← su3StereoInv_zero, su3Stereo_inv,smul_zero]

noncomputable def su3PoleFiberCoordinate (U : Mat3) : Mat3 :=
  star (su3PoleSection (su3LastColumn U)) * U

theorem su3PoleFiberCoordinate_specialUnitary (U : Mat3)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (hp : su3LastColumn U ∈ su3PoleOpen) :
    su3PoleFiberCoordinate U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  let S : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
    ⟨su3PoleSection (su3LastColumn U),
      su3PoleSection_specialUnitary _ (su3LastColumn_unit U hU) hp⟩
  exact mul_mem (star S).property hU

theorem su3PoleFiberCoordinate_lastColumn (U : Mat3)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (hp : su3LastColumn U ∈ su3PoleOpen) :
    su3LastColumn (su3PoleFiberCoordinate U) = su3North := by
  let S := su3PoleSection (su3LastColumn U)
  have hs := su3PoleSection_specialUnitary _ (su3LastColumn_unit U hU) hp
  have hcol : su3LastColumn S = su3LastColumn U := su3PoleSection_lastColumn _ hp
  have hL : star S*S = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hs).1
  change su3LastColumn (star S*U) = su3North
  rw [su3LastColumn_mul,← hcol,← su3LastColumn_mul,hL,su3LastColumn_one]

noncomputable def su3PoleDeform (t : ℝ) (U : Mat3) : Mat3 :=
  su3PoleSection (su3StereoContract t (su3LastColumn U)) * su3PoleFiberCoordinate U

theorem su3PoleDeform_specialUnitary (t : ℝ) (U : Mat3)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (hp : su3LastColumn U ∈ su3PoleOpen) :
    su3PoleDeform t U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  mul_mem (su3PoleSection_specialUnitary _ (su3StereoInv_unit _) (su3StereoInv_mem_pole _))
    (su3PoleFiberCoordinate_specialUnitary U hU hp)

theorem su3PoleDeform_lastColumn (t : ℝ) (U : Mat3)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (hp : su3LastColumn U ∈ su3PoleOpen) :
    su3LastColumn (su3PoleDeform t U) = su3StereoContract t (su3LastColumn U) := by
  rw [su3PoleDeform,su3LastColumn_mul,su3PoleFiberCoordinate_lastColumn U hU hp,su3MulVec_north]
  exact su3PoleSection_lastColumn _ (su3StereoInv_mem_pole _)

theorem su3PoleDeform_zero (U : Mat3)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (hp : su3LastColumn U ∈ su3PoleOpen) :
    su3PoleDeform 0 U = U := by
  let S := su3PoleSection (su3LastColumn U)
  have hs := su3PoleSection_specialUnitary _ (su3LastColumn_unit U hU) hp
  have hR : S*star S = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hs).1
  rw [su3PoleDeform,su3StereoContract_zero _ (su3LastColumn_unit U hU) hp,su3PoleFiberCoordinate]
  change S*(star S*U) = U
  rw [← mul_assoc,hR,one_mul]

theorem su3PoleDeform_one (U : Mat3)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (hp : su3LastColumn U ∈ su3PoleOpen) :
    ∃ z w : ℂ, ‖z‖^2+‖w‖^2=1 ∧
      su3PoleDeform 1 U = su3PoleSection (-su3North) * embeddedSU2Block z w := by
  obtain ⟨z,w,hzw,he⟩ := (su3LastColumn_stabilizer_exact _
      (su3PoleFiberCoordinate_specialUnitary U hU hp)).mp (su3PoleFiberCoordinate_lastColumn U hU hp)
  exact ⟨z,w,hzw,by rw [su3PoleDeform,su3StereoContract_one,he]⟩

theorem su3PoleDeform_fixes_south_fiber (t : ℝ) (U : Mat3)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (hs : su3LastColumn U = -su3North) :
    su3PoleDeform t U = U := by
  have hp : su3LastColumn U ∈ su3PoleOpen := by
    rw [hs,← su3StereoInv_zero]
    exact su3StereoInv_mem_pole _
  have h0 := su3PoleDeform_zero U hU hp
  unfold su3PoleDeform at *
  rw [hs,su3StereoContract_south]
  simpa only [hs,su3StereoContract_south] using h0

noncomputable def su3TranslatedPoleDeform (P : Mat3) (t : ℝ) (U : Mat3) : Mat3 :=
  P * su3PoleDeform t (star P*U)

theorem su3Translate_to_pole_open (P U : Mat3)
    (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hp : su3LastColumn U ≠ su3LastColumn P) :
    star P*U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧ su3LastColumn (star P*U) ∈ su3PoleOpen := by
  let Q : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨P,hP⟩
  have hM : star P*U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := mul_mem (star Q).property hU
  have hR : P*star P = 1 := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.mem_specialUnitaryGroup_iff.mp hP).1
  refine ⟨hM,(su3PoleOpen_iff_not_north _ (su3LastColumn_unit _ hM)).mpr ?_⟩
  intro h
  apply hp
  calc
    su3LastColumn U = su3LastColumn (P*(star P*U)) := by rw [← mul_assoc,hR,one_mul]
    _ = su3LastColumn P := by rw [su3LastColumn_mul,h,su3MulVec_north]

theorem su3TranslatedPoleDeform_retract (P U : Mat3)
    (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hp : su3LastColumn U ≠ su3LastColumn P) :
    (∀ t, su3TranslatedPoleDeform P t U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) ∧
    su3TranslatedPoleDeform P 0 U = U ∧
    ∃ z w : ℂ, ‖z‖^2+‖w‖^2=1 ∧
      su3TranslatedPoleDeform P 1 U = (P * su3PoleSection (-su3North)) * embeddedSU2Block z w := by
  obtain ⟨hM,hV⟩ := su3Translate_to_pole_open P U hP hU hp
  have hR : P*star P = 1 := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.mem_specialUnitaryGroup_iff.mp hP).1
  refine ⟨fun t => mul_mem hP (su3PoleDeform_specialUnitary t _ hM hV),?_,?_⟩
  · rw [su3TranslatedPoleDeform,su3PoleDeform_zero _ hM hV,← mul_assoc,hR,one_mul]
  · obtain ⟨z,w,hzw,he⟩ := su3PoleDeform_one _ hM hV
    exact ⟨z,w,hzw,by rw [su3TranslatedPoleDeform,he,mul_assoc]⟩

end SAQG.Foundation.WessZumino
