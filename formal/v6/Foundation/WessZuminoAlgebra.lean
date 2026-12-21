import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-! Algebra of the oriented SU(3) trace three-form. This does not
derive Maurer--Cartan: the smooth field module supplies that theorem. -/
set_option autoImplicit false
namespace SAQG.Foundation.WessZumino

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

def comm (A B : Mat3) : Mat3 := A*B-B*A

def cartan (A B C : Mat3) : ℂ := Matrix.trace (A * comm B C)

def traceWedgeCube (A B C : Mat3) : ℂ :=
  Matrix.trace (A*B*C + B*C*A + C*A*B - A*C*B - C*B*A - B*A*C)

theorem traceWedgeCube_eq (A B C : Mat3) : traceWedgeCube A B C = 3 * cartan A B C := by
  unfold traceWedgeCube cartan comm
  simp only [mul_sub,Matrix.trace_add,Matrix.trace_sub,← mul_assoc]
  rw [Matrix.trace_mul_cycle B C A, Matrix.trace_mul_cycle A B C]
  rw [Matrix.trace_mul_cycle C B A, Matrix.trace_mul_cycle A C B]
  ring

theorem comm_swap (A B : Mat3) : comm A B = - comm B A := by unfold comm; abel

theorem cartan_add_left (A A' B C : Mat3) :
    cartan (A+A') B C = cartan A B C + cartan A' B C := by
  simp [cartan,add_mul]

theorem cartan_sub_left (A A' B C : Mat3) :
    cartan (A-A') B C = cartan A B C - cartan A' B C := by
  simp [cartan,sub_mul]

theorem cartan_neg_left (A B C : Mat3) :
    cartan (-A) B C = -cartan A B C := by simp [cartan]

theorem cartan_swap_right (A B C : Mat3) :
    cartan A B C = -cartan A C B := by
  unfold cartan
  rw [comm_swap B C,mul_neg,Matrix.trace_neg]

theorem cartan_cycle (A B C : Mat3) :
    cartan A B C = cartan B C A := by
  unfold cartan comm
  simp only [mul_sub,Matrix.trace_sub,← mul_assoc]
  rw [Matrix.trace_mul_cycle B C A, Matrix.trace_mul_cycle A C B]

theorem cartan_pair_swap (A B C D : Mat3) :
    cartan (comm A B) C D = cartan (comm C D) A B :=
  Matrix.trace_mul_comm _ _

theorem trace_comm_move (A B C : Mat3) :
    Matrix.trace (comm A B * C) = Matrix.trace (A * comm B C) := by
  unfold comm
  simp only [sub_mul,mul_sub,Matrix.trace_sub,← mul_assoc]
  rw [Matrix.trace_mul_cycle B A C, Matrix.trace_mul_cycle C B A]

theorem comm_Jacobi (A B C : Mat3) :
    comm A (comm B C) + comm B (comm C A) + comm C (comm A B) = 0 := by
  unfold comm
  noncomm_ring

theorem cartan_comm_cyclic (V A B C : Mat3) :
    cartan (comm V A) B C + cartan (comm V B) C A + cartan (comm V C) A B = 0 := by
  unfold cartan
  simp_rw [trace_comm_move V]
  rw [← Matrix.trace_add,← Matrix.trace_add,← mul_add,← mul_add,comm_Jacobi,mul_zero,Matrix.trace_zero]

/-- Leibniz variation of one third of the oriented trace wedge cube.
The derivative is put in the first slot in each term, by cyclicity. -/
def cartanLeibniz {α : Type*} (J : α → Mat3) (D : α → α → Mat3)
    (v a b c : α) : ℂ :=
  cartan (D v a) (J b) (J c) +
  cartan (D v b) (J c) (J a) +
  cartan (D v c) (J a) (J b)

theorem cartanLeibniz_is_boundary {α : Type*} (J : α → Mat3) (D : α → α → Mat3)
    (hMC : ∀ x y, D x y - D y x = -comm (J x) (J y)) (v a b c : α) :
    cartanLeibniz J D v a b c =
      cartanLeibniz J D a v b c + cartanLeibniz J D b v c a + cartanLeibniz J D c v a b := by
  let V := J v
  let A := J a
  let B := J b
  let C := J c
  have h₁ : cartan (D v a) B C - cartan (D a v) B C = -cartan (comm V A) B C := by
    rw [← cartan_sub_left,hMC,cartan_neg_left]
  have h₂ : cartan (D v b) C A - cartan (D b v) C A = -cartan (comm V B) C A := by
    rw [← cartan_sub_left,hMC,cartan_neg_left]
  have h₃ : cartan (D v c) A B - cartan (D c v) A B = -cartan (comm V C) A B := by
    rw [← cartan_sub_left,hMC,cartan_neg_left]
  have h₄ : cartan (D a b) C V + cartan (D b a) V C = cartan (comm V C) A B := by
    rw [cartan_swap_right (D b a) V C, ← sub_eq_add_neg, ← cartan_sub_left,hMC,cartan_neg_left,
      cartan_pair_swap,comm_swap C V,cartan_neg_left,neg_neg]
  have h₅ : cartan (D b c) A V + cartan (D c b) V A = cartan (comm V A) B C := by
    rw [cartan_swap_right (D c b) V A, ← sub_eq_add_neg, ← cartan_sub_left,hMC,cartan_neg_left,
      cartan_pair_swap,comm_swap A V,cartan_neg_left,neg_neg]
  have h₆ : cartan (D c a) B V + cartan (D a c) V B = cartan (comm V B) C A := by
    rw [cartan_swap_right (D a c) V B, ← sub_eq_add_neg, ← cartan_sub_left,hMC,cartan_neg_left,
      cartan_pair_swap,comm_swap B V,cartan_neg_left,neg_neg]
  change cartan (D v a) B C + cartan (D v b) C A + cartan (D v c) A B =
    (cartan (D a v) B C + cartan (D a b) C V + cartan (D a c) V B) +
    (cartan (D b v) C A + cartan (D b c) A V + cartan (D b a) V C) +
    (cartan (D c v) A B + cartan (D c a) B V + cartan (D c b) V A)
  linear_combination h₁+h₂+h₃-h₄-h₅-h₆-2*cartan_comm_cyclic V A B C

end SAQG.Foundation.WessZumino
