import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing

/-! §17: finite dimensional Dyson identity on the original compressed
port. Rectangular e implements the same physical injection on both sides
of the signed first-order load, unlike the dressed rank-one squared port. -/
namespace SAQG.Full.Dynamics
open Matrix
noncomputable section
set_option maxHeartbeats 950000
variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [CommRing R]

theorem rectangular_port_dyson (F X Y : Matrix ι ι R) (e : Matrix ι κ R)
    (c : Matrix κ κ R) (p : Matrix κ ι R)
    (hX : X*F=1) (hY : (F+e*c*p)*Y=1) :
    let Q := p*X*e
    let P := p*Y*e
    P+Q*c*P=Q := by
  intro Q P
  have h := congrArg (fun Z : Matrix ι ι R => X*Z) hY
  have hy : Y+(X*(e*c*p))*Y=X := by
    simpa only [← Matrix.mul_assoc X, Matrix.mul_add, Matrix.add_mul, hX, Matrix.one_mul, Matrix.mul_one] using h
  have hp := congrArg (fun Z : Matrix ι ι R => p*Z*e) hy
  simp only [Matrix.mul_add, Matrix.add_mul] at hp
  unfold Q P
  simpa only [Matrix.mul_assoc] using hp

theorem rectangular_loaded_port_inverse_identity (F X Y : Matrix ι ι R) (e : Matrix ι κ R)
    (c qInv : Matrix κ κ R) (p : Matrix κ ι R)
    (hX : X*F=1) (hY : (F+e*c*p)*Y=1)
    (hq : qInv*(p*X*e)=1) :
    (qInv+c)*(p*Y*e)=1 := by
  let Q := p*X*e
  let P := p*Y*e
  change (qInv+c)*P=1
  have h : P+Q*c*P=Q := rectangular_port_dyson F X Y e c p hX hY
  have h' := congrArg (fun Z : Matrix κ κ R => qInv*Z) h
  change qInv*Q=1 at hq
  calc
    (qInv+c)*P = qInv*(P+Q*c*P) := by
      rw [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc qInv (Q*c) P,
        ← Matrix.mul_assoc qInv Q c, hq, Matrix.one_mul]
    _ = 1 := h'.trans hq

#print axioms rectangular_port_dyson
#print axioms rectangular_loaded_port_inverse_identity
end
end SAQG.Full.Dynamics
