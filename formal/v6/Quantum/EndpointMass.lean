import Std

/-!
# The supported real mass: explicit Clifford octet and a moving contact
SAQG: *The dynamics of shared area*, sixth ed. revised, 20 December 2026.
Labels `org:clifford`, `org:mass`. Algebraic results: no Hilbert-space, spectral
positivity, determinant, analytic continuation or causal hypothesis is implicit.
Coordinates use the quaternion basis (1,i,j,k) in both halves of the octet.
-/
set_option autoImplicit false
namespace SAQG.Lane3
universe u

@[ext] structure V4 (R : Type u) where
  a : R
  b : R
  c : R
  d : R
  deriving Repr

@[ext] structure Oct (R : Type u) where
  top : V4 R
  bot : V4 R
  deriving Repr

variable {R : Type u} [Lean.Grind.CommRing R]

def qadd (x y : V4 R) : V4 R := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def qscale (t : R) (x : V4 R) : V4 R := ⟨t*x.a,t*x.b,t*x.c,t*x.d⟩
def qneg (x : V4 R) : V4 R := ⟨-x.a,-x.b,-x.c,-x.d⟩
def qi (x : V4 R) : V4 R := ⟨-x.b,x.a,-x.d,x.c⟩
def qj (x : V4 R) : V4 R := ⟨-x.c,x.d,x.a,-x.b⟩
def add (x y : Oct R) : Oct R := ⟨qadd x.top y.top,qadd x.bot y.bot⟩
def scl (t : R) (x : Oct R) : Oct R := ⟨qscale t x.top,qscale t x.bot⟩
def qdot (x y : V4 R) : R := x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d
def dot (x y : Oct R) : R := qdot x.top y.top + qdot x.bot y.bot

/-- Four real signed permutations, exactly the displayed 4+4 blocks. -/
inductive Gen where | g0 | g1 | g2 | g3 deriving DecidableEq, Repr

def G : Gen → Oct R → Oct R
  | .g0, x => ⟨x.top,qneg x.bot⟩
  | .g1, x => ⟨x.bot,x.top⟩
  | .g2, x => ⟨qi x.bot,qneg (qi x.top)⟩
  | .g3, x => ⟨qj x.bot,qneg (qj x.top)⟩

theorem generator_square (i : Gen) (x : Oct R) : G i (G i x) = x := by
  cases i <;> ext <;> simp [G,qi,qj,qneg] <;> grind

theorem generator_anticommute (i j : Gen) (different : i ≠ j) (x : Oct R) :
    G i (G j x) = scl (-1) (G j (G i x)) := by
  cases i <;> cases j <;> try (contradiction)
  all_goals ext <;> simp [G,qi,qj,qneg,qscale,scl] <;> grind

theorem generator_symmetric (i : Gen) (u v : Oct R) :
    dot (G i u) v = dot u (G i v) := by
  cases i <;> simp only [dot,qdot,G,qi,qj,qneg] <;> grind

/-- Real first-order mass on the fully loaded single support. Here A and B
are signed amplitudes r_a, r_b; the manuscript's lower-case a,b are squares. -/
def mass (m X A B : R) (x : Oct R) : Oct R :=
  add (add (scl m (G .g0 x)) (scl X (G .g1 x)))
      (add (scl A (G .g2 x)) (scl B (G .g3 x)))

theorem mass_symmetric (m X A B : R) (u v : Oct R) :
    dot (mass m X A B u) v = dot u (mass m X A B v) := by
  simp only [dot,qdot,mass,add,qadd,scl,qscale,G,qi,qj,qneg]
  grind

theorem mass_square (m X A B : R) (u : Oct R) :
    mass m X A B (mass m X A B u) = scl (m*m + X*X + A*A + B*B) u := by
  ext <;> simp only [mass,add,qadd,scl,qscale,G,qi,qj,qneg] <;> grind

theorem mass_norm_identity (m X A B : R) (u : Oct R) :
    dot (mass m X A B u) (mass m X A B u) =
      (m*m + X*X + A*A + B*B) * dot u u := by
  rw [mass_symmetric, mass_square]
  simp only [dot,qdot,scl,qscale]
  grind

/-- A two-mode moving support, H=[[h,g],[g,l]], P=diag(1,0). No sign or
commutation condition on h,g,l is needed for this algebraic identity. -/
def moving (h g l X A B : R) (u : Oct R × Oct R) : Oct R × Oct R :=
  (add (mass h X A B u.1) (scl g (G .g0 u.2)),
   add (scl g (G .g0 u.1)) (scl l (G .g0 u.2)))

def cross (X A B : R) (u : Oct R) : Oct R := G .g0 (mass 0 X A B u)

theorem moving_square (h g l X A B : R) (u v : Oct R) :
    moving h g l X A B (moving h g l X A B (u,v)) =
      (add (scl (h*h+g*g+X*X+A*A+B*B) u)
        (add (scl (g*(h+l)) v) (scl (-g) (cross X A B v))),
       add (scl (l*l+g*g) v)
        (add (scl (g*(h+l)) u) (scl g (cross X A B u)))) := by
  apply Prod.ext
  all_goals ext <;> simp only [moving,cross,mass,add,qadd,scl,qscale,G,qi,qj,qneg] <;> grind

/-- On the genuine two-mode moving support, the opposite signs of the
commutator give K²=-|r|², not +|r|². -/
theorem cross_square (X A B : R) (u : Oct R) :
    cross X A B (cross X A B u) = scl (-(X*X+A*A+B*B)) u := by
  ext <;> simp only [cross,mass,add,qadd,scl,qscale,G,qi,qj,qneg] <;> grind

def sqStep (h g l X A B : R) (z : Oct R × Oct R) : Oct R × Oct R :=
  moving h g l X A B (moving h g l X A B z)
def pairScl (t : R) (z : Oct R × Oct R) : Oct R × Oct R := (scl t z.1,scl t z.2)
def pairAdd (u v : Oct R × Oct R) : Oct R × Oct R := (add u.1 v.1,add u.2 v.2)
def poleSum (h g l s : R) : R := h*h + l*l + 2*g*g + s
def poleProduct (h g l s : R) : R := (h*l-g*g)*(h*l-g*g) + s*l*l

set_option maxHeartbeats 2000000 in
/-- An actual annihilating polynomial of the loaded 16-coordinate squared
operator, derived from the explicit moving step, not assumed from the spectrum.
In particular the coefficient of s in the constant term is l², not h². -/
theorem pole_polynomial (h g l X A B : R) (z : Oct R × Oct R) :
    pairAdd (sqStep h g l X A B (sqStep h g l X A B z))
      (pairScl (poleProduct h g l (X*X+A*A+B*B)) z) =
        pairScl (poleSum h g l (X*X+A*A+B*B)) (sqStep h g l X A B z) := by
  rcases z with ⟨u,v⟩
  simp only [sqStep, moving_square]
  apply Prod.ext
  all_goals ext <;> simp only [pairAdd,pairScl,poleSum,poleProduct,cross,mass,
      add,qadd,scl,qscale,G,qi,qj,qneg] <;> grind

/-- The frequency-shifted two-mode pole polynomial; its ratio to the unloaded
one is 1+sT, provided the denominator is nonzero. No division is needed here.
Each eigenvalue is constrained by the previous operator theorem; no determinant
multiplicity or functional-calculus result is claimed. -/
def freqPoly (h g l s lam : R) : R :=
  lam*lam + poleSum h g l s*lam + poleProduct h g l s

theorem contact_transfer_numerator (h g l s lam : R) :
    freqPoly h g l s lam = freqPoly h g l 0 lam + s*(lam+l*l) := by
  simp only [freqPoly, poleSum, poleProduct]
  grind

section GeneralSupport
open Lean.Grind
variable {E : Type u} [Ring E]

/-- Distribute an individual product from two tensor factors by commuting
only the two middle letters. There is no assumption that H and P commute. -/
private theorem shuffle {a b c d : E} (comm : b*c=c*b) :
    (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [Semiring.mul_assoc, ← Semiring.mul_assoc b, comm,
      Semiring.mul_assoc c, ← Semiring.mul_assoc a]

/-- `org:mass` in an arbitrary operator ring: H and P denote their identity
lifts on the copy factor; U and V denote the lifted G₀ and G(r).
The commutations between different tensor factors are stated individually.
No [H,P]=0, positivity, self-adjointness or finite-dimensionality is used.
The concrete octet and two-mode support above do not assume these relations. -/
theorem lifted_square (H P U V s : E)
    (hu : U*H=H*U) (up : U*P=P*U) (vh : V*H=H*V) (vp : V*P=P*V)
    (proj : P*P=P) (unit : U*U=1) (cliff : V*V=s) (anti : V*U=-(U*V)) :
    (H*U+P*V)*(H*U+P*V) = H*H+P*s+(H*P-P*H)*(U*V) := by
  rw [Semiring.left_distrib, Semiring.right_distrib, Semiring.right_distrib]
  rw [shuffle hu,shuffle vh,shuffle up,shuffle vp,unit,Semiring.mul_one,proj,cliff,anti,Ring.mul_neg]
  rw [Ring.sub_eq_add_neg, Semiring.right_distrib,Ring.neg_mul]
  simp only [Semiring.add_assoc, Semiring.add_comm, AddCommMonoid.add_left_comm]

end GeneralSupport

end SAQG.Lane3

#print axioms SAQG.Lane3.generator_square
#print axioms SAQG.Lane3.generator_anticommute
#print axioms SAQG.Lane3.generator_symmetric
#print axioms SAQG.Lane3.mass_symmetric
#print axioms SAQG.Lane3.mass_square
#print axioms SAQG.Lane3.mass_norm_identity
#print axioms SAQG.Lane3.moving_square

#print axioms SAQG.Lane3.cross_square
#print axioms SAQG.Lane3.pole_polynomial
#print axioms SAQG.Lane3.contact_transfer_numerator

#print axioms SAQG.Lane3.lifted_square
