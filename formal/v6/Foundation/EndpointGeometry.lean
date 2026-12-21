import Foundation.Microgeometry

/-!
# Oppositely oriented SAQG end pairs
Pinned source: revision 45f0de419440aa86d08b2ddceabcf7a812ec4e9f,
`papers/theory/main.tex`, section "Locating the end of a ribbon",
subsections "A commuting center with a noncommuting relative shape"
and "Area transport and a width experiment" (lines 652–723).
All equalities are algebraic identities. No operator-domain, continuity,
spectral, or quantum-gravity hypothesis is smuggled into the scalar lemmas.

The first implementation is an explicit representation on bivariate formal
power series. For a polynomial, its coefficient family is extended by zero.
The operators are multiplication by a coordinate and formal differentiation,
not commuting scalar stand-ins for quantum operators. No Hilbert-space or
self-adjointness assertion is made. `a` stands for i θ / 2.
-/
set_option autoImplicit false
namespace SAQG.Foundation.EndpointGeometry
open Lean.Grind SAQG.Foundation
attribute [local instance] Ring.intCast Semiring.natCast

variable {R : Type} [CommRing R]
abbrev Coeff (R : Type) := Nat → Nat → R

def ofN {R : Type} [CommRing R] : Nat → R
  | 0 => 0
  | n+1 => ofN n + 1

def x₁ (f : Coeff R) : Coeff R
  | 0, _ => 0
  | n+1, m => f n m
def x₂ (f : Coeff R) : Coeff R
  | _, 0 => 0
  | n, m+1 => f n m
def partial₁ (f : Coeff R) (n m : Nat) : R := ((ofN n : R) + 1) * f (n+1) m
def partial₂ (f : Coeff R) (n m : Nat) : R := ((ofN m : R) + 1) * f n (m+1)
def bp₁ (a : R) (f : Coeff R) (n m : Nat) : R := x₁ f n m + a * partial₂ f n m
def bp₂ (a : R) (f : Coeff R) (n m : Nat) : R := x₂ f n m - a * partial₁ f n m
def bm₁ (a : R) (f : Coeff R) (n m : Nat) : R := x₁ f n m - a * partial₂ f n m
def bm₂ (a : R) (f : Coeff R) (n m : Nat) : R := x₂ f n m + a * partial₁ f n m
def comm (A B : Coeff R → Coeff R) (f : Coeff R) (n m : Nat) : R :=
  A (B f) n m - B (A f) n m

set_option maxHeartbeats 2000000

theorem deriv_coord₁ (f : Coeff R) (n m : Nat) :
    comm partial₁ x₁ f n m = f n m := by
  cases n <;> simp [ofN, comm, x₁, partial₁] <;> grind

theorem positive_end_bracket (a : R) (f : Coeff R) (n m : Nat) :
    comm (bp₁ a) (bp₂ a) f n m = (2*a) * f n m := by
  cases n <;> cases m <;> simp [ofN, comm, bp₁, bp₂, x₁, x₂, partial₁, partial₂] <;> grind

theorem negative_end_bracket (a : R) (f : Coeff R) (n m : Nat) :
    comm (bm₁ a) (bm₂ a) f n m = -(2*a) * f n m := by
  cases n <;> cases m <;> simp [ofN, comm, bm₁, bm₂, x₁, x₂, partial₁, partial₂] <;> grind

theorem opposite_end_cross (a : R) (f : Coeff R) (n m : Nat) :
    comm (bp₁ a) (bm₁ a) f n m = 0 ∧ comm (bp₁ a) (bm₂ a) f n m = 0 ∧
    comm (bp₂ a) (bm₁ a) f n m = 0 ∧ comm (bp₂ a) (bm₂ a) f n m = 0 := by
  cases n <;> cases m <;>
    simp [ofN, comm, bp₁, bp₂, bm₁, bm₂, x₁, x₂, partial₁, partial₂] <;> grind

/-- Numerator b₊¹ b₋² − b₊² b₋¹. Composition order is essential. -/
def orientedOverlap (a : R) (f : Coeff R) (n m : Nat) : R :=
  bp₁ a (bm₂ a f) n m - bp₂ a (bm₁ a f) n m

/-- In two dimensions the symmetrized Euler operator is E + 1, not E. -/
def eulerPlusOne (f : Coeff R) (n m : Nat) : R :=
  ((ofN n : R) + (ofN m : R) + 1) * f n m

theorem ordered_overlap (a : R) (f : Coeff R) (n m : Nat) :
    orientedOverlap a f n m = (2*a) * eulerPlusOne f n m := by
  cases n <;> cases m <;>
    simp [ofN, orientedOverlap, bp₁, bp₂, bm₁, bm₂, eulerPlusOne, x₁, x₂, partial₁, partial₂] <;> grind

/-- Symmetrization computed on the same representation as the endpoint products. -/
theorem symmetrized_euler (f : Coeff R) (n m : Nat) :
    x₁ (partial₁ f) n m + partial₁ (x₁ f) n m + x₂ (partial₂ f) n m + partial₂ (x₂ f) n m =
      2 * eulerPlusOne f n m := by
  cases n <;> cases m <;> simp [ofN, x₁, x₂, partial₁, partial₂, eulerPlusOne] <;> grind

def dilation (imag hbar : R) (f : Coeff R) (n m : Nat) : R :=
  -(imag*hbar) * eulerPlusOne f n m

/-- Division-free form of L = -D/ℏ, as an operator identity with θL=b₊ᵀεb₋.
No division by θ or ℏ is hidden in the formal statement. -/
theorem overlap_dilation (a imag theta hbar : R) (ha : 2*a = imag*theta)
    (f : Coeff R) (n m : Nat) :
    hbar * orientedOverlap a f n m + theta * dilation imag hbar f n m = 0 := by
  rw [ordered_overlap, ha]; unfold dilation; grind

/-- The inertia identity in the text with denominators cleared:
2 I_D λ (b₊ᵀεb₋)² = θ² D². Both squares denote composition, so the
identity is proved coefficientwise for every state rather than inferred
from trial eigenvalues. For the divided version assume θ and I_D nonzero. -/
theorem overlap_square_inertia (a imag theta hbar inertia lam : R)
    (ha : 2*a = imag*theta) (hI : (2*inertia)*lam = hbar*hbar)
    (f : Coeff R) (n m : Nat) :
    (2*inertia)*lam * orientedOverlap a (orientedOverlap a f) n m =
      (theta*theta) * dilation imag hbar (dilation imag hbar f) n m := by
  rw [hI, ordered_overlap]
  unfold eulerPlusOne dilation
  rw [ordered_overlap, ha]
  unfold eulerPlusOne
  grind

/-- Checks the ordering term even on the constant coefficient. -/
theorem overlap_on_constant_term (a : R) (f : Coeff R) :
    orientedOverlap a f 0 0 = (2*a) * f 0 0 := by
  rw [ordered_overlap]; simp [ofN, eulerPlusOne] <;> grind



/-- All four mixed brackets of C and Π on the coefficient representation,
where Π_b=-iℏ∂_b. The minus sign compensates [X_b,∂_b]=-1. -/
def momentum₁ (ih : R) (f : Coeff R) (n m : Nat) : R := -ih * partial₁ f n m
def momentum₂ (ih : R) (f : Coeff R) (n m : Nat) : R := -ih * partial₂ f n m
theorem cotangent_brackets (ih : R) (f : Coeff R) (n m : Nat) :
    comm x₁ (momentum₁ ih) f n m = ih * f n m ∧ comm x₁ (momentum₂ ih) f n m = 0 ∧
    comm x₂ (momentum₁ ih) f n m = 0 ∧ comm x₂ (momentum₂ ih) f n m = ih * f n m := by
  cases n <;> cases m <;>
    simp [ofN, comm, momentum₁, momentum₂, x₁, x₂, partial₁, partial₂] <;> grind

theorem center_and_relative_brackets (f : Coeff R) (n m : Nat) :
    comm x₁ x₂ f n m = 0 ∧ comm partial₁ partial₂ f n m = 0 := by
  cases n <;> cases m <;> simp [ofN, comm, x₁, x₂, partial₁, partial₂] <;> grind

/-- Coordinate and momentum densities under an invertible material-frame map.
Inverse parameters are witnesses rather than totalized divisions. -/
structure M2 (K : Type) where
  a : K
  b : K
  c : K
  d : K
  deriving DecidableEq

def scaled (k : R) (v : PlaneVector R) : PlaneVector R := ⟨k*v.u, k*v.v⟩
def omega (v : PlaneVector R) : PlaneVector R := ⟨v.v, -v.u⟩
def det (m : M2 R) : R := m.a*m.d - m.b*m.c
def transpose (m : M2 R) : M2 R := ⟨m.a,m.c,m.b,m.d⟩
def adj (m : M2 R) : M2 R := ⟨m.d,-m.b,-m.c,m.a⟩
def applyM (m : M2 R) (v : PlaneVector R) : PlaneVector R := ⟨m.a*v.u+m.b*v.v, m.c*v.u+m.d*v.v⟩
def mmul (m n : M2 R) : M2 R :=
  ⟨m.a*n.a+m.b*n.c,m.a*n.b+m.b*n.d,m.c*n.a+m.d*n.c,m.c*n.b+m.d*n.d⟩
def mscale (s : R) (m : M2 R) : M2 R := ⟨s*m.a,s*m.b,s*m.c,s*m.d⟩
def areaPair (v w : PlaneVector R) : R := v.u*w.v-v.v*w.u
def pairing (v w : PlaneVector R) : R := v.u*w.u+v.v*w.v

theorem orientation_follows_determinant (m : M2 R) (v w : PlaneVector R) :
    areaPair (applyM m v) (applyM m w) = det m * areaPair v w := by
  simp [areaPair, applyM, det]; grind

theorem omega_intertwines (m : M2 R) (v : PlaneVector R) :
    omega (applyM m v) = applyM (transpose (adj m)) (omega v) := by
  cases m; cases v; simp [omega, applyM, transpose, adj]; grind

def cotransport (m : M2 R) (u : R) (v : PlaneVector R) : PlaneVector R :=
  scaled u (applyM (transpose (adj m)) v)
def relTransport (m : M2 R) (u : R) (y : PlaneVector R) : PlaneVector R :=
  scaled (u*u) (applyM m y)

/-- Inverse-transpose momentum transport preserves its pairing with the
transported center. The witness u satisfies u det M = 1. -/
theorem pairing_transport (m : M2 R) (u : R) (hu : det m * u = 1) (c p : PlaneVector R) :
    pairing (applyM m c) (cotransport m u p) = pairing c p := by
  have h : pairing (applyM m c) (cotransport m u p) =
      (det m * u) * pairing c p := by
    simp [pairing, applyM, cotransport, scaled, transpose, adj, det]; grind
  rw [h, hu]; grind

/-- If k=ℏ/θ, θ' = θ/det M sends k to det M * k. The resulting
relative-coordinate transport is MY/(det M)², not just MY. -/
theorem area_transport (m : M2 R) (u k : R) (hu : det m * u = 1) (y : PlaneVector R) :
    scaled (det m * k) (omega (relTransport m u y)) =
      cotransport m u (scaled k (omega y)) := by
  have he : (det m * k) * (u*u) = u*k := by grind
  have hs (x z : R) (v : PlaneVector R) : scaled x (omega (scaled z v)) = scaled (x*z) (omega v) := by
    cases v; simp [scaled, omega]; grind
  unfold relTransport
  rw [hs, he, omega_intertwines]
  cases m; cases y; simp [cotransport, scaled, applyM, transpose, adj, omega]; grind

/-- Conversely the physical momentum transport forces this relative-coordinate
law when the symplectic scale k and det M have inverses. -/
theorem area_transport_unique (m : M2 R) (u k kinv : R) (hu : det m * u = 1)
    (hk : k * kinv = 1) (y z : PlaneVector R)
    (h : scaled (det m * k) (omega z) = cotransport m u (scaled k (omega y))) :
    z = relTransport m u y := by
  have E := h.trans (area_transport m u k hu y).symm
  have hi : (det m * k) * (u * kinv) = 1 := by grind
  generalize det m * k = t at E hi
  generalize relTransport m u y = q at E ⊢
  cases z; cases q
  simp [omega, scaled] at E ⊢
  grind

theorem isotropic_cubic (s v : R) (h : s*v = 1) (y : PlaneVector R) :
    relTransport ⟨s,0,0,s⟩ (v*v) y = scaled (v*v*v) y := by
  have h1 : s*(v*v*v*v) = v*v*v := by grind
  cases y; simp [relTransport, scaled, applyM]; grind

/-- Every end sign in a concrete local paired comparison is opposite
to the other one, with the coefficient normalization iθ/2 chosen
for the orientation of `plusEnd` in its common physical frame. -/
theorem opposite_registered_orientation {Point Frame Width Area : Type}
    {r k : Nat} {n : RibbonNetwork Point Frame Width Area r k} (p : n.MatchedPair) :
    p.minusEnd.2.sign = -(p.plusEnd.2.sign : R) := by
  rw [← p.opposite]
  apply EndSide.sign_reverse

/-- Formal Laurent grades model the common smooth-core area derivative
on powers of √x. This is the algebraic grading calculation from lines
697–715, not an assertion that Laurent vectors are square integrable
under dx/x. Input wavefunctions for the analytic theory need a domain. -/
abbrev AreaCoeff (R : Type) := Int → Coeff R

def areaShift (delta : Int) (A : Coeff R → Coeff R)
    (f : AreaCoeff R) (k : Int) : Coeff R := A (f (k-delta))

def areaD (ihHalf : R) (f : AreaCoeff R) (k : Int) (n m : Nat) : R :=
  -ihHalf * (Int.cast k) * f k n m

def areaComm (A B : AreaCoeff R → AreaCoeff R) (f : AreaCoeff R)
    (k : Int) (n m : Nat) : R := A (B f) k n m - B (A f) k n m

/-- At the same scalar scale, multiplication and differentiation shift
the shape degree by one. Taking x-derivatives compares the scaled,
not the unrescaled, operator. -/
theorem areaD_graded (delta k : Int) (ihHalf : R) (A : Coeff R → Coeff R)
    (sl : ∀ (s : R) (f : Coeff R) (n m : Nat),
      A (fun i j => s*f i j) n m = s*A f n m)
    (f : AreaCoeff R) (n m : Nat) :
    areaComm (areaD ihHalf) (areaShift delta A) f k n m =
      -ihHalf * (Int.cast delta) * areaShift delta A f k n m := by
  unfold areaComm areaD areaShift
  rw [sl, Ring.intCast_sub]
  grind

theorem bp₁_scalar (a s : R) (f : Coeff R) (n m : Nat) :
    bp₁ a (fun i j => s*f i j) n m = s*bp₁ a f n m := by
  cases n <;> simp [bp₁,x₁,partial₂] <;> grind

/-- [D_x,b₊¹]=+iℏ b₊¹/2, with b₊¹ scaled by x⁻¹/². -/
theorem areaD_positive_end_first (a ihHalf : R) (f : AreaCoeff R)
    (k : Int) (n m : Nat) :
    areaComm (areaD ihHalf) (areaShift (-1) (bp₁ a)) f k n m =
      ihHalf * areaShift (-1) (bp₁ a) f k n m := by
  rw [areaD_graded (-1) k ihHalf (bp₁ a) (bp₁_scalar a), Ring.intCast_neg_one]
  grind

def shapeDHalf (ihHalf : R) (f : AreaCoeff R) (k : Int) : Coeff R :=
  dilation 1 ihHalf (f k)

/-- Generator D_x + D/2 for holding the proper center and momentum fixed. -/
def fixedGenerator (ihHalf : R) (f : AreaCoeff R) (k : Int) (n m : Nat) : R :=
  areaD ihHalf f k n m + shapeDHalf ihHalf f k n m

theorem fixedGenerator_center_first (ihHalf : R) (f : AreaCoeff R)
    (k : Int) (n m : Nat) :
    areaComm (fixedGenerator ihHalf) (areaShift (-1) x₁) f k n m = 0 := by
  unfold areaComm fixedGenerator areaD areaShift shapeDHalf dilation
  cases n <;> simp [x₁, eulerPlusOne, ofN] <;> grind

theorem fixedGenerator_momentum_second (ihHalf ih : R) (f : AreaCoeff R)
    (k : Int) (n m : Nat) :
    areaComm (fixedGenerator ihHalf) (areaShift 1 (momentum₂ ih)) f k n m = 0 := by
  unfold areaComm fixedGenerator areaD areaShift shapeDHalf dilation momentum₂ partial₂
  simp [eulerPlusOne, ofN, Ring.intCast_sub, Ring.intCast_one]
  grind

theorem fixedGenerator_center_second (ihHalf : R) (f : AreaCoeff R)
    (k : Int) (n m : Nat) :
    areaComm (fixedGenerator ihHalf) (areaShift (-1) x₂) f k n m = 0 := by
  unfold areaComm fixedGenerator areaD areaShift shapeDHalf dilation
  cases m <;> simp [x₂, eulerPlusOne, ofN] <;> grind

theorem fixedGenerator_momentum_first (ihHalf ih : R) (f : AreaCoeff R)
    (k : Int) (n m : Nat) :
    areaComm (fixedGenerator ihHalf) (areaShift 1 (momentum₁ ih)) f k n m = 0 := by
  unfold areaComm fixedGenerator areaD areaShift shapeDHalf dilation momentum₁ partial₁
  simp [eulerPlusOne, ofN, Ring.intCast_sub, Ring.intCast_one]
  grind

/-- A quarter-turn of the common plane changes the coordinate labels,
not the conditions on which areas and operands are registered. -/
theorem omega_preserves_oriented_area (y z : PlaneVector R) :
    areaPair (omega y) (omega z) = areaPair y z := by
  simp [areaPair, omega]
  grind

end SAQG.Foundation.EndpointGeometry
