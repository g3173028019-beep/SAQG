import Foundation.WessZuminoSU3LastColumn

/-! The stabilizer is identified with Mathlib's actual 2-by-2 SU(2)
via a genuine injective continuous group inclusion, not only a
coordinate label for the normalized upper-left blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexConjugate
namespace SAQG.Foundation.WessZumino

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

def su2Pad (A : Mat2) : Mat3 := !![A 0 0,A 0 1,0;A 1 0,A 1 1,0;0,0,1]

def su2Unpad (U : Mat3) : Mat2 := !![U 0 0,U 0 1;U 1 0,U 1 1]

theorem su2Unpad_pad (A : Mat2) : su2Unpad (su2Pad A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem su2Pad_injective : Function.Injective su2Pad := fun A B h => by
  have he := congrArg su2Unpad h
  simpa only [su2Unpad_pad] using he

theorem su2Pad_one : su2Pad (1 : Mat2) = (1 : Mat3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [su2Pad,Matrix.one_apply]

theorem su2Pad_mul (A B : Mat2) : su2Pad (A*B) = su2Pad A * su2Pad B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [su2Pad,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three,Matrix.vecMul,dotProduct]

theorem su2Pad_star (A : Mat2) : su2Pad (star A) = star (su2Pad A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [su2Pad,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]

theorem su2Pad_det (A : Mat2) : (su2Pad A).det = A.det := by
  norm_num [su2Pad,Matrix.det_fin_three,Matrix.det_fin_two]

theorem su2Pad_specialUnitary_iff (A : Mat2) :
    su2Pad A ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ↔
      A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  simp only [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff',
    ← su2Pad_star,← su2Pad_mul,su2Pad_det,← su2Pad_one,su2Pad_injective.eq_iff]

def su2ToSU3 :
    Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.specialUnitaryGroup (Fin 3) ℂ where
  toFun A := ⟨su2Pad A.val,(su2Pad_specialUnitary_iff A.val).2 A.2⟩
  map_one' := Subtype.ext su2Pad_one
  map_mul' A B := Subtype.ext (su2Pad_mul A.val B.val)

theorem su2ToSU3_injective : Function.Injective su2ToSU3 := by
  intro A B h
  apply Subtype.ext
  exact su2Pad_injective (congrArg Subtype.val h)

theorem su2Pad_continuous : Continuous su2Pad := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_apply_apply _ _

theorem su2ToSU3_continuous : Continuous su2ToSU3 :=
  (su2Pad_continuous.comp continuous_subtypeVal).subtype_mk _

theorem su2Pad_fixes_north (A : Mat2) : su3LastColumn (su2Pad A) = su3North := by
  funext i
  fin_cases i <;> rfl

theorem su2ToSU3_range_exact (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    U ∈ Set.range su2ToSU3 ↔ su3LastColumn U.val = su3North := by
  constructor
  · rintro ⟨A,rfl⟩
    exact su2Pad_fixes_north A.val
  · intro h
    obtain ⟨z,w,_,he⟩ := (su3LastColumn_stabilizer_exact U.val U.2).1 h
    let A : Mat2 := !![z,w;-conj w,conj z]
    have hp : su2Pad A = U.val := he.symm
    have hA : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      (su2Pad_specialUnitary_iff A).1 (hp.symm ▸ U.2)
    exact ⟨⟨A,hA⟩,Subtype.ext hp⟩

end SAQG.Foundation.WessZumino
