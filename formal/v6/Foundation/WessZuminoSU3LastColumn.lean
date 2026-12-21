import Foundation.WessZuminoSU2HopfChart

/-! The genuine SU(3) last-column map takes values in the Euclidean
unit sphere of C^3 (S^5). Its point stabilizer is exactly the actual
upper-left SU(2) sphere of blocks verified earlier. No bundle exact
sequence, homotopy group or homology generator is asserted here. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexConjugate
namespace SAQG.Foundation.WessZumino

abbrev SU3Column := Fin 3 → ℂ

def su3LastColumn (U : Mat3) : SU3Column := fun i => U i 2

def su3North : SU3Column := ![0,0,1]

def IsSU3UnitColumn (v : SU3Column) : Prop := ‖v 0‖^2 + ‖v 1‖^2 + ‖v 2‖^2 = 1

theorem su3LastColumn_one : su3LastColumn (1 : Mat3) = su3North := by
  funext i
  fin_cases i <;> norm_num [su3LastColumn,su3North,Matrix.one_apply]

theorem su3LastColumn_mul (U V : Mat3) :
    su3LastColumn (U*V) = U.mulVec (su3LastColumn V) := rfl

theorem su3MulVec_north (U : Mat3) : U.mulVec su3North = su3LastColumn U := by
  funext i
  simp [su3North,su3LastColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem su3LastColumn_unit (U : Mat3) (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    IsSU3UnitColumn (su3LastColumn U) := by
  have hstar := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
  have h := congrArg (fun M : Mat3 => (M 2 2).re) hstar
  simpa [IsSU3UnitColumn,su3LastColumn,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,Complex.conj_mul',Complex.add_re,← Complex.ofReal_pow] using h

theorem embeddedSU2_lastColumn (z w : ℂ) : su3LastColumn (embeddedSU2Block z w) = su3North := by
  funext i
  fin_cases i <;> rfl

theorem su3LastColumn_stabilizer_exact (U : Mat3)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    su3LastColumn U = su3North ↔
      ∃ z w : ℂ, ‖z‖^2+‖w‖^2=1 ∧ U = embeddedSU2Block z w := by
  constructor
  · intro hN
    have hmem := Matrix.mem_specialUnitaryGroup_iff.mp hU
    have hLL := Matrix.mem_unitaryGroup_iff'.mp hmem.1
    have hRR := Matrix.mem_unitaryGroup_iff.mp hmem.1
    have h02 : U 0 2 = 0 := congrFun hN 0
    have h12 : U 1 2 = 0 := congrFun hN 1
    have h22 : U 2 2 = 1 := congrFun hN 2
    have hrow (j : Fin 3) : U 2 j = (1 : Mat3) 2 j := by
      have h := congrArg (fun M : Mat3 => M 2 j) hLL
      simpa [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.mul_apply,
        Fin.sum_univ_three,h02,h12,h22] using h
    have h20 : U 2 0 = 0 := by simpa [Matrix.one_apply] using hrow 0
    have h21 : U 2 1 = 0 := by simpa [Matrix.one_apply] using hrow 1
    have hU' : U = !![U 0 0,U 0 1,0;U 1 0,U 1 1,0;0,0,1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h02,h12,h22,h20,h21]
    have hDet : U 0 0*U 1 1-U 0 1*U 1 0=1 := by
      have h := hmem.2
      conv at h => lhs; rw [hU']
      simpa [Matrix.det_fin_three] using h
    let V : Mat3 := !![U 1 1,-U 0 1,0;-U 1 0,U 0 0,0;0,0,1]
    have hMul : U*V = 1 := by
      conv => lhs; lhs; rw [hU']
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [V,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,Matrix.vecMul,dotProduct]
      all_goals first | (ring_nf; done) | linear_combination hDet
    have hAdj : star U = V := by
      calc
        star U = star U*(U*V) := by rw [hMul,mul_one]
        _ = V := by rw [← mul_assoc,hLL,one_mul]
    have h11 : U 1 1 = conj (U 0 0) := by
      have h := congrArg (fun M : Mat3 => M 0 0) hAdj
      simpa [V,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply] using h.symm
    have h10 : U 1 0 = -conj (U 0 1) := by
      have h := congrArg (fun M : Mat3 => M 1 0) hAdj
      have h' : conj (U 0 1) = -U 1 0 := by
        simpa [V,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply] using h
      linear_combination h'
    have hz := congrArg (fun M : Mat3 => (M 0 0).re) hRR
    have hS : ‖U 0 0‖^2 + ‖U 0 1‖^2 = 1 := by
      simpa [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.mul_apply,
        Fin.sum_univ_three,h02,Matrix.one_apply,Complex.mul_conj',Complex.add_re,← Complex.ofReal_pow] using hz
    refine ⟨U 0 0,U 0 1,hS,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [embeddedSU2Block,h02,h12,h22,h20,h21,h10,h11]
  · rintro ⟨z,w,_,rfl⟩
    exact embeddedSU2_lastColumn z w

theorem su3LastColumn_fiber_exact (S U : Mat3)
    (hS : S ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    su3LastColumn U = su3LastColumn S ↔
      ∃ z w : ℂ, ‖z‖^2+‖w‖^2=1 ∧ U = S * embeddedSU2Block z w := by
  have hSl := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hS).1
  have hSr := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hS).1
  constructor
  · intro h
    let s : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨S,hS⟩
    have hi : star S ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := (star s).property
    have hW : star S * U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := mul_mem hi hU
    have hn : su3LastColumn (star S * U) = su3North := by
      rw [su3LastColumn_mul,h,← su3LastColumn_mul,hSl,su3LastColumn_one]
    obtain ⟨z,w,hzw,he⟩ := (su3LastColumn_stabilizer_exact _ hW).mp hn
    refine ⟨z,w,hzw,?_⟩
    rw [← he,← mul_assoc,hSr,one_mul]
  · rintro ⟨z,w,_,rfl⟩
    rw [su3LastColumn_mul,embeddedSU2_lastColumn,su3MulVec_north]

end SAQG.Foundation.WessZumino
