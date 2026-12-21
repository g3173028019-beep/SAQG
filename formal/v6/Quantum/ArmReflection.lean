import Std

/-!
SAQG (sixth ed., 20 December 2026): the spin junction, before `org:ports`.
The construction is over a commutative ring where the arm count is invertible.
The finite list enumerates the arms (in an application each physical arm once).
This file proves reflection and the two sectors, not a spin representation
classification or a derivation of a heat-kernel integral.
-/
set_option autoImplicit false
namespace SAQG.Lane3.Junction
universe u v
attribute [local instance] Lean.Grind.Semiring.natCast
variable {R : Type u} [Lean.Grind.CommRing R] {I : Type v}

def total (A : List I) (u : I → R) : R :=
  match A with | [] => 0 | j::js => u j + total js u

theorem total_sub_const (A : List I) (u : I → R) (w : R) :
    total A (fun j => w - u j) = (A.length : R)*w - total A u := by
  induction A with
  | nil => simp only [total,List.length_nil,Lean.Grind.Semiring.natCast_zero]; grind
  | cons i js ih =>
    simp only [total,List.length_cons,ih]
    rw [Lean.Grind.Semiring.natCast_succ]
    grind

def scatter (A : List I) (d : R) (u : I → R) (i : I) : R :=
  2*d*total A u-u i

/-- Continuity at the junction and conservation of total current select
S=2Π−1 uniquely. Assumes equality of the summed complex amplitudes as in
the stated lossless equal-arm boundary model, not as a general rule. -/
theorem boundary_forces_scatter (A : List I) (u v : I → R) (w d : R)
    (hinv : d*(A.length : R)=1) (common : ∀ i, u i+v i=w)
    (current : total A u = total A v) :
    v=scatter A d u := by
  have hv : v = fun j => w - u j := by funext i; grind [common i]
  rw [hv,total_sub_const] at current
  have hdouble : (A.length : R)*w = 2*total A u := by grind
  have hc := congrArg (d*·) hdouble
  funext i
  simp only [scatter]
  grind [common i]

theorem scatter_preserves_current (A : List I) (d : R)
    (hinv : d*(A.length : R)=1) (u : I → R) :
    total A (scatter A d u)=total A u := by
  unfold scatter
  rw [total_sub_const]
  grind

theorem scatter_involutive (A : List I) (d : R)
    (hinv : d*(A.length : R)=1) (u : I → R) :
    scatter A d (scatter A d u)=u := by
  funext i
  change 2*d*total A (scatter A d u)-(2*d*total A u-u i) = u i
  rw [scatter_preserves_current A d hinv]; grind

theorem scatter_zero_sum (A : List I) (d : R) (u : I → R)
    (hz : total A u = 0) : scatter A d u = fun i => -u i := by
  funext i; simp only [scatter,hz]; grind

theorem total_uniform (A : List I) (c : R) : total A (fun _ => c) = (A.length : R)*c := by
  induction A with
  | nil => simp only [total,List.length_nil,Lean.Grind.Semiring.natCast_zero]; grind
  | cons i js ih => simp only [total,List.length_cons,ih]; rw [Lean.Grind.Semiring.natCast_succ]; grind

theorem scatter_uniform (A : List I) (d c : R) (hinv : d*(A.length : R)=1) :
    scatter A d (fun _ => c) = fun _ => c := by
  funext i; simp only [scatter,total_uniform]; grind

/-- Two spin indices in a fixed basis: coordinate order 00,01,10,11. -/
@[ext] structure Pair (R : Type u) where
  v00 : R
  v01 : R
  v10 : R
  v11 : R

def crossing (z : Pair R) : Pair R := ⟨-z.v00,-z.v10,-z.v01,-z.v11⟩
def singlet (s : R) : Pair R := ⟨0,s,-s,0⟩
def triplet (a b c : R) : Pair R := ⟨a,b,b,c⟩
def negPair (z : Pair R) : Pair R := ⟨-z.v00,-z.v01,-z.v10,-z.v11⟩
def plus (x y : Pair R) : Pair R :=
  ⟨x.v00+y.v00,x.v01+y.v01,x.v10+y.v10,x.v11+y.v11⟩

theorem crossing_singlet (s : R) : crossing (singlet s) = singlet s := by
  ext <;> simp only [crossing,singlet] <;> grind
theorem crossing_triplet (a b c : R) : crossing (triplet a b c) = negPair (triplet a b c) := by
  rfl

/-- Explicit normal coordinates for the two crossing sectors, over any field
in which 2 is invertible; includes the rest-frame real and complex cases. -/
theorem crossing_decomposition (z : Pair R) (k : R) (half : k*2=1) :
    z = plus (singlet (k*(z.v01-z.v10))) (triplet z.v00 (k*(z.v01+z.v10)) z.v11) := by
  ext <;> simp only [plus,singlet,triplet] <;> grind

theorem crossing_decomposition_unique (s t a b c x y z k : R) (half : k*2=1)
    (h : plus (singlet s) (triplet a b c) = plus (singlet t) (triplet x y z)) :
    s=t ∧ a=x ∧ b=y ∧ c=z := by
  have h0 := congrArg Pair.v00 h
  have h1 := congrArg Pair.v01 h
  have h2 := congrArg Pair.v10 h
  have h3 := congrArg Pair.v11 h
  simp only [plus,singlet,triplet] at h0 h1 h2 h3
  have w1 : (2:R)*s=2*t := by grind
  have w2 := congrArg (k*·) w1
  grind

end SAQG.Lane3.Junction

#print axioms SAQG.Lane3.Junction.total_sub_const
#print axioms SAQG.Lane3.Junction.boundary_forces_scatter
#print axioms SAQG.Lane3.Junction.scatter_preserves_current
#print axioms SAQG.Lane3.Junction.scatter_involutive
#print axioms SAQG.Lane3.Junction.scatter_zero_sum
#print axioms SAQG.Lane3.Junction.total_uniform
#print axioms SAQG.Lane3.Junction.scatter_uniform
#print axioms SAQG.Lane3.Junction.crossing_singlet
#print axioms SAQG.Lane3.Junction.crossing_triplet
#print axioms SAQG.Lane3.Junction.crossing_decomposition
#print axioms SAQG.Lane3.Junction.crossing_decomposition_unique
