import Std

/-! Part V §“A cancellation fixed by the equation of motion”, rev:cancel.
The proof keeps all operator factors ordered. In the field-theory application,
the gauge choice and on-shell derivatives justify the Hessian/dressing formulas.
-/
namespace SAQG.Release
open Lean.Grind

/-- Correction to the open-leg Hessian: H + H B H. -/
def ricciHessian {A : Type} [Ring A] (H B : A) : A := H + H*B*H

/-- The right source vector is dressed by 1+H B. -/
def rightDressing {A : Type} [Ring A] (H B : A) : A := 1 + H*B

/-- For symmetric H and B this is the transpose of the right dressing. -/
def leftDressing {A : Type} [Ring A] (H B : A) : A := 1 + B*H

/-- rev:cancel third entry: corrected propagator on the dressed source
equals the bare propagator, with no requirement that H and B commute. -/
theorem ricci_propagator_source {A : Type} [Ring A] (H B G D : A)
    (bareInv : H*G = 1) (correctedInv : D * ricciHessian H B = 1) :
    D * rightDressing H B = G := by
  have he : ricciHessian H B * G = rightDressing H B := by
    unfold ricciHessian rightDressing
    rw [Semiring.right_distrib, Semiring.mul_assoc (H*B) H G, bareInv, Semiring.mul_one]
  rw [← he, ← Semiring.mul_assoc, correctedInv, Semiring.one_mul]

/-- rev:cancel fourth entry. The additional exchanged term equals the same B
as the extra contact, even as a noncommutative operator identity. -/
theorem ricci_exchange {A : Type} [Ring A] (H B G D : A)
    (bareInv : H*G = 1) (correctedInv : D * ricciHessian H B = 1) :
    leftDressing H B * D * rightDressing H B = G + B := by
  rw [Semiring.mul_assoc, ricci_propagator_source H B G D bareInv correctedInv]
  unfold leftDressing
  rw [Semiring.right_distrib, Semiring.one_mul, Semiring.mul_assoc, bareInv, Semiring.mul_one]

/-- Exchange with the same bilinear pairing as the contact: no restriction to
orthogonal vectors, normalized source values or an individual common eigenmode. -/
theorem ricci_exchange_minus_contact {A : Type} [Ring A] {K : Type} [Ring K]
    (H B G D : A)
    (bareInv : H*G = 1) (correctedInv : D * ricciHessian H B = 1)
    (contract : A → K) (additive : ∀ a b, contract (a+b) = contract a + contract b) :
    contract (leftDressing H B * D * rightDressing H B) - contract B = contract G := by
  rw [ricci_exchange H B G D bareInv correctedInv, additive]
  have : ∀ x y : K, x+y-y=x := by
    intro x y
    rw [Ring.sub_eq_add_neg, Semiring.add_assoc, Semiring.add_comm y (-y), Ring.neg_add_cancel, Semiring.add_zero]
  exact this _ _

#print axioms ricci_propagator_source
#print axioms ricci_exchange
#print axioms ricci_exchange_minus_contact
end SAQG.Release
