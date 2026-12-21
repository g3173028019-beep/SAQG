import Foundation.WessZuminoSU3Pivot

/-! A complex rank-one Householder section of the genuine SU(3)
last-column map over a punctured unit sphere, with determinant
correction leaving the last column fixed. This gives the geometric
section needed over an enlarged hemisphere. No homology fact is
used. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexConjugate
namespace SAQG.Foundation.WessZumino

def su3PoleVector (v : SU3Column) : SU3Column := su3North - v
def su3PoleDenom (v : SU3Column) : ℂ := 1 - conj (v 2)
def su3PoleOpen : Set SU3Column := {v | v 2 ≠ 1}

noncomputable def su3PoleRank (v : SU3Column) : Mat3 :=
  Matrix.vecMulVec (su3PoleVector v) (star (su3PoleVector v))

noncomputable def su3PoleRaw (v : SU3Column) : Mat3 :=
  1 - (su3PoleDenom v)⁻¹ • su3PoleRank v

theorem su3PoleDenom_ne (v : SU3Column) (hp : v ∈ su3PoleOpen) :
    su3PoleDenom v ≠ 0 := by
  intro h
  have h' : conj (v 2) = 1 := (sub_eq_zero.mp h).symm
  have h'' := congrArg conj h'
  exact hp (by simpa using h'')

theorem su3PoleOpen_iff_not_north (v : SU3Column) (hv : IsSU3UnitColumn v) :
    v ∈ su3PoleOpen ↔ v ≠ su3North := by
  change (v 2 ≠ 1) ↔ v ≠ su3North
  constructor
  · intro h he
    exact h (by rw [he]; rfl)
  · intro h hn
    have hs : ‖v 0‖^2 + ‖v 1‖^2 = 0 := by
      unfold IsSU3UnitColumn at hv
      rw [hn,norm_one,one_pow] at hv
      linarith
    have h0 : v 0 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v 1‖])
    have h1 : v 1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v 0‖])
    apply h
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact hn

theorem su3PoleRank_star (v : SU3Column) : star (su3PoleRank v) = su3PoleRank v := by
  rw [su3PoleRank,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_vecMulVec,star_star]

theorem su3PoleNorm_identity (v : SU3Column) (hv : IsSU3UnitColumn v) :
    (star (su3PoleVector v)) ⬝ᵥ su3PoleVector v =
      su3PoleDenom v + star (su3PoleDenom v) := by
  obtain ⟨_,h⟩ := su3PivotRaw_algebra v
    (Real.sqrt (‖v 0‖^2+‖v 2‖^2))
    (Real.sq_sqrt (by positivity)) hv
  have h0 : su3PoleVector v 0 = -v 0 := zero_sub _
  have h1 : su3PoleVector v 1 = -v 1 := zero_sub _
  have h2 : su3PoleVector v 2 = 1-v 2 := rfl
  simp only [dotProduct,Fin.sum_univ_three,Pi.star_apply,h0,h1,h2,su3PoleDenom,
    star_sub,star_one,Complex.star_def,map_neg,map_sub,map_one,Complex.conj_conj]
  linear_combination h

theorem su3PoleRank_square (v : SU3Column) (hv : IsSU3UnitColumn v) :
    su3PoleRank v * su3PoleRank v =
      (su3PoleDenom v+star (su3PoleDenom v)) • su3PoleRank v := by
  unfold su3PoleRank
  rw [Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul,su3PoleNorm_identity v hv]

theorem su3PoleRaw_unitary (v : SU3Column) (hv : IsSU3UnitColumn v) (hp : v ∈ su3PoleOpen) :
    su3PoleRaw v ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  let c := su3PoleDenom v
  let R := su3PoleRank v
  have hc : c ≠ 0 := su3PoleDenom_ne v hp
  have hcc : star c ≠ 0 := by simpa using hc
  have he : (star c)⁻¹*c⁻¹*(c+star c) = (star c)⁻¹ + c⁻¹ := by
    field_simp
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change star (1 - c⁻¹ • R) * (1-c⁻¹ • R) = 1
  rw [star_sub,star_one,star_smul,star_inv₀,show star R = R from su3PoleRank_star v]
  calc
    (1 - (star c)⁻¹ • R) * (1 - c⁻¹ • R) =
      1 - c⁻¹ • R - (star c)⁻¹ • R + ((star c)⁻¹*c⁻¹) • (R*R) := by
        rw [sub_mul,one_mul,mul_sub,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul]
        abel
    _ = 1 := by
      rw [show R*R = (c+star c) • R from su3PoleRank_square v hv,smul_smul,he,add_smul]
      abel

theorem su3PoleRaw_lastColumn (v : SU3Column) (hp : v ∈ su3PoleOpen) :
    su3LastColumn (su3PoleRaw v) = v := by
  have hc := su3PoleDenom_ne v hp
  funext i
  have hr : su3PoleRank v i 2 = (su3PoleVector v i) * su3PoleDenom v := by
    change su3PoleVector v i * star (su3PoleVector v 2) = _
    have h2 : su3PoleVector v 2 = 1-v 2 := rfl
    rw [h2,star_sub,star_one]
    rfl
  change (1:Mat3) i 2-(su3PoleDenom v)⁻¹*su3PoleRank v i 2 = _
  rw [hr,mul_comm (su3PoleVector v i),← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  change su3LastColumn (1:Mat3) i - _ = _
  rw [su3LastColumn_one]
  simp [su3PoleVector]

noncomputable def su3DetCorrection (d : ℂ) : Mat3 :=
  Matrix.diagonal ![star d, 1, 1]

theorem su3DetCorrection_det (d : ℂ) : (su3DetCorrection d).det = star d := by
  simp [su3DetCorrection,Matrix.det_diagonal,Fin.prod_univ_three]

theorem su3DetCorrection_lastColumn (d : ℂ) :
    su3LastColumn (su3DetCorrection d) = su3North := by
  funext i
  fin_cases i <;> norm_num [su3LastColumn,su3DetCorrection,su3North,Matrix.diagonal_apply]

theorem su3DetCorrection_unitary (d : ℂ) (hd : d*star d = 1) :
    su3DetCorrection d ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  unfold su3DetCorrection
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.diagonal_apply,Matrix.one_apply,hd]
  exact hd

noncomputable def su3PoleSection (v : SU3Column) : Mat3 :=
  su3PoleRaw v * su3DetCorrection (su3PoleRaw v).det

theorem su3PoleSection_specialUnitary (v : SU3Column) (hv : IsSU3UnitColumn v) (hp : v ∈ su3PoleOpen) :
    su3PoleSection v ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  have hU := su3PoleRaw_unitary v hv hp
  have hD : (su3PoleRaw v).det * star (su3PoleRaw v).det = 1 := by
    have he := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp hU)
    simpa [Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose] using he
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · exact mul_mem hU (su3DetCorrection_unitary _ hD)
  · rw [su3PoleSection,Matrix.det_mul,su3DetCorrection_det,hD]

theorem su3PoleSection_lastColumn (v : SU3Column) (hp : v ∈ su3PoleOpen) :
    su3LastColumn (su3PoleSection v) = v := by
  rw [su3PoleSection,su3LastColumn_mul,su3DetCorrection_lastColumn,su3MulVec_north,
    su3PoleRaw_lastColumn v hp]

end SAQG.Foundation.WessZumino
