import Foundation.WessZuminoAlgebra

/-! Trace normalization for the local Polyakov--Wiegmann identity.
The 3-form is exactly the six-term alternating trace cube, not a
three-form divided by 3, and the 2-form is the alternating trace
pair of the left current of the first factor with the right current
of the second. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SAQG.Foundation.WessZumino

def pwTracePair (M N : Mat3) : ℂ := Matrix.trace (M*N)

theorem pwTracePair_sub_left (M N P : Mat3) :
    pwTracePair (M-N) P = pwTracePair M P-pwTracePair N P := by
  simp only [pwTracePair,sub_mul,Matrix.trace_sub]

theorem pwTracePair_sub_right (M N P : Mat3) :
    pwTracePair M (N-P) = pwTracePair M N-pwTracePair M P := by
  simp only [pwTracePair,mul_sub,Matrix.trace_sub]

theorem pwTracePair_neg_left (M N : Mat3) : pwTracePair (-M) N = -pwTracePair M N := by
  simp only [pwTracePair,neg_mul,Matrix.trace_neg]

theorem cartan_add_middle (X A B C : Mat3) :
    cartan X (A+B) C = cartan X A C + cartan X B C := by
  rw [cartan_cycle X,cartan_add_left,cartan_cycle A C X,cartan_cycle B C X]
  rw [cartan_cycle C X A,cartan_cycle C X B]

theorem cartan_add_right (X Y A B : Mat3) :
    cartan X Y (A+B) = cartan X Y A + cartan X Y B := by
  rw [← cartan_cycle (A+B) X Y,cartan_add_left,cartan_cycle A,cartan_cycle B]

theorem cartan_neg_all (X Y Z : Mat3) : cartan (-X) (-Y) (-Z) = -cartan X Y Z := by
  rw [cartan_neg_left]
  unfold cartan comm
  rw [neg_mul_neg,neg_mul_neg]

theorem pwTracePair_comm_left (X Y Z : Mat3) :
    pwTracePair (comm X Y) Z = cartan Z X Y := Matrix.trace_mul_comm _ _

def pwMixed {ι : Type*} (L R : ι → Mat3) (a b c : ι) : ℂ :=
  pwTracePair (comm (L a) (L b)) (R c) +
  pwTracePair (comm (L b) (L c)) (R a) +
  pwTracePair (comm (L c) (L a)) (R b) +
  pwTracePair (L a) (comm (R b) (R c)) +
  pwTracePair (L b) (comm (R c) (R a)) +
  pwTracePair (L c) (comm (R a) (R b))

theorem traceWedgeCube_sum {ι : Type*} (L R : ι → Mat3) (a b c : ι) :
    traceWedgeCube (L a+R a) (L b+R b) (L c+R c) =
      traceWedgeCube (L a) (L b) (L c) + traceWedgeCube (R a) (R b) (R c) +
        3 * pwMixed L R a b c := by
  have hP (M N P : Mat3) : pwTracePair M (comm N P) = cartan M N P := rfl
  unfold pwMixed
  rw [pwTracePair_comm_left (L a) (L b) (R c),
    pwTracePair_comm_left (L b) (L c) (R a),pwTracePair_comm_left (L c) (L a) (R b),
    hP (L a) (R b) (R c),hP (L b) (R c) (R a),hP (L c) (R a) (R b)]
  simp only [traceWedgeCube_eq,cartan_add_left,cartan_add_middle,cartan_add_right]
  rw [← cartan_cycle (R c) (L a) (L b),cartan_cycle (L a) (R b) (L c),
    cartan_cycle (R a) (L b) (R c),← cartan_cycle (L c) (R a) (R b)]
  ring

end SAQG.Foundation.WessZumino
