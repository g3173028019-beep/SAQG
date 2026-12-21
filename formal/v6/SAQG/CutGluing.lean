import Std

/-!
Sixth revised edition, 2026-12-20: `papers/theory/main.tex`, commit
`45f0de419440aa86d08b2ddceabcf7a812ec4e9f`.
Exact ordered-field kernel checks (not numerical floating-point tests).
The four-dimensional geometry is not constructed by these lemmas.
-/
namespace SAQG.Sixth.CutGluing

/-- A succession of one or more future transfers, not a reflexive closure. -/
inductive FuturePath {V : Type} (step : V → V → Prop) : V → V → Prop
| single {x y} : step x y → FuturePath step x y
| extend {x y z} : FuturePath step x y → step y z → FuturePath step x z

/-- §8, following normal:wedge. Increasing `v⋅centroid` implies an acyclic
transfer order. Applies to any type of cut and any transitive strict relation. -/
theorem future_path_increases {V S : Type} {step : V → V → Prop}
    (rank : V → S) (lt : S → S → Prop)
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (localRise : ∀ {a b}, step a b → lt (rank a) (rank b))
    {x y : V} (p : FuturePath step x y) : lt (rank x) (rank y) := by
  induction p with
  | single h => exact localRise h
  | extend _ h ih => exact trans ih (localRise h)

theorem no_future_cycle {V S : Type} {step : V → V → Prop}
    (rank : V → S) (lt : S → S → Prop)
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (irrefl : ∀ a, ¬ lt a a)
    (localRise : ∀ {a b}, step a b → lt (rank a) (rank b))
    (x : V) : ¬ FuturePath step x x :=
  fun h => irrefl _ (future_path_increases rank lt trans localRise h)

open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
    [Std.IsLinearOrder K] [OrderedRing K]

private theorem toPos {a b : K} : a < b ↔ 0 < b-a := OrderedAdd.sub_pos_iff.symm
private theorem squarePos {a : K} (ha : 0 < a) : 0 < a^2 :=
  OrderedRing.sq_pos (Preorder.ne_of_gt ha)

/-- Across an internal facet the larger centroid entry changes from the
lower-weight axis to the higher-weight one. All unchanged axes are in `rest`. -/
theorem internal_centroid_rise (v₁ v₂ lo hi rest : K)
    (hv : v₁ < v₂) (hc : lo < hi) :
    rest + v₁*hi + v₂*lo < rest + v₁*lo + v₂*hi := by
  apply (toPos).2
  have h := OrderedRing.mul_pos ((toPos).1 hv) ((toPos).1 hc)
  have e : rest + v₁*lo + v₂*hi - (rest + v₁*hi + v₂*lo) = (v₂-v₁)*(hi-lo) := by grind
  rw [e]; exact h

/-- Across cube face i the centroid displacement is (1+e_i)/5. -/
theorem upper_cube_centroid_rise (v₁ v₂ v₃ v₄ vi : K)
    (h₁ : 0 < v₁) (h₂ : 0 < v₂) (h₃ : 0 < v₃) (h₄ : 0 < v₄) (hi : 0 < vi) :
    0 < (v₁ + v₂ + v₃ + v₄ + vi)/5 := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.2 (by grind))

/-- Positive lower bound common to finitely many positive thresholds. -/
private theorem finite_cap (xs : List K) (pos : ∀ x ∈ xs, 0 < x) :
    ∃ ε : K, 0 < ε ∧ ∀ x ∈ xs, ε ≤ x := by
  induction xs with
  | nil => exact ⟨1, OrderedRing.zero_lt_one, by simp⟩
  | cons x xs ih =>
    have hx := pos x (by simp)
    obtain ⟨e, he, hexs⟩ := ih (by intro t ht; exact pos t (by simp [ht]))
    by_cases h : x ≤ e
    · refine ⟨x, hx, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with htx | htx
      · subst t; exact Std.le_refl _
      · exact Std.le_trans h (hexs t htx)
    · refine ⟨e, he, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with htx | htx
      · subst t; grind
      · exact hexs t htx

/-- One strictly positive ε makes the inverse-metric norm negative for
*every* covector in a finite family. Each entry (s,d) records |n|² and n⋅v.
For the coordinate and coordinate-difference covectors of §8.3, s∈{1,2}
and nonvanishing of d means vᵢ≠0 or vᵢ≠vⱼ, respectively. -/
theorem simultaneous_timelike_normals (normals : List (K × K))
    (admissible : ∀ p ∈ normals, 0 < p.1 ∧ p.2 ≠ 0) :
    ∃ ε : K, 0 < ε ∧ ∀ p ∈ normals, p.1 - (1 + ε⁻¹)*p.2^2 < 0 := by
  let cap := fun p : K × K => p.2^2 / p.1
  have pos : ∀ t ∈ normals.map cap, 0 < t := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hs, hd⟩ := admissible p hp
    unfold cap; rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (OrderedRing.sq_pos hd) (Field.IsOrdered.inv_pos_iff.mpr hs)
  obtain ⟨e, he, bounds⟩ := finite_cap _ pos
  refine ⟨e, he, ?_⟩
  intro p hp
  obtain ⟨hs, hd⟩ := admissible p hp
  have hb := bounds (cap p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  change e ≤ p.2^2 / p.1 at hb
  rw [Field.div_eq_mul_inv] at hb
  have h₁ := (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hs).mp hb
  have h₂ := OrderedRing.mul_pos he (OrderedRing.sq_pos hd)
  have hh : (p.1 - (1 + e⁻¹)*p.2^2)*e < 0*e := by
    have cancel : e⁻¹*e = 1 := Field.inv_mul_cancel (Preorder.ne_of_gt he)
    have eq : (p.1 - (1 + e⁻¹)*p.2^2)*e = e*p.1 - e*p.2^2 - (e⁻¹*e)*p.2^2 := by grind
    rw [eq, cancel]; grind
  exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_right he).mp hh

/-- Axes of the four-dimensional integer cube chart from §8.3. -/
inductive Axis | a | b | c | d deriving DecidableEq

/-- A chart vector stores *five times* each centroid coordinate. Thus the
actual future moves have exactly the increments in the manuscript divided by 5. -/
abbrev Vec (K : Type) := Axis → K

def dot (v p : Vec K) : K :=
  v .a * p .a + v .b * p .b + v .c * p .c + v .d * p .d

def bump (i : Axis) (p : Vec K) (t : K) : Vec K :=
  fun k => if k = i then p k + t else p k

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
private theorem bump_dot (i : Axis) (p v : Vec K) (t : K) :
    dot v (bump i p t) = dot v p + v i * t := by
  cases i <;> simp [dot, bump] <;> grind

/-- Work on a supergraph of all the admissible simplex-centroid moves: the
actual triangulation can only restrict the allowed edges further. Internal
moves transfer one fifth from one axis to another; upper-face moves add
(one+e_i)/5 in the original chart. This is not a particle light cone. -/
inductive CentroidStep (v : Vec K) : Vec K → Vec K → Prop
| internal (p : Vec K) (i j : Axis) (towards : v i < v j) :
    CentroidStep v p (bump j (bump i p (-1)) 1)
| upper (p : Vec K) (i : Axis) :
    CentroidStep v p (bump i (fun k => p k + 1) 1)

theorem centroid_clock_rises (v : Vec K) (pos : ∀ i, 0 < v i)
    {p q : Vec K} (edge : CentroidStep v p q) : dot v p < dot v q := by
  cases edge with
  | internal i j h =>
    rw [bump_dot, bump_dot]
    grind
  | upper i =>
    rw [bump_dot]
    have h := pos i
    have ha := pos Axis.a
    have hb := pos Axis.b
    have hc := pos Axis.c
    have hd := pos Axis.d
    unfold dot
    grind

/-- No nonempty path in this explicit four-axis edge model closes. -/
theorem centroid_graph_acyclic (v : Vec K) (pos : ∀ i, 0 < v i) (p : Vec K) :
    ¬ FuturePath (CentroidStep v) p p :=
  no_future_cycle (dot v) (· < ·) (fun hab hbc => Std.lt_trans hab hbc)
    Preorder.lt_irrefl (centroid_clock_rises v pos) p

/-- Charge-weighted sum of wedge differences along a developed flat chain.
This uses one common frame and one fixed q; it does not set a curved
closed-star holonomy to zero. The common 1/ℏ factor is suppressed. -/
def chainAction (q x : K) : List K → K
  | [] => 0
  | y :: ys => q*(y-x) + chainAction q y ys

def endRapidity (x : K) : List K → K
  | [] => x
  | y :: ys => endRapidity y ys

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem flat_chain_telescopes (q x : K) (ys : List K) :
    chainAction q x ys = q*(endRapidity x ys - x) := by
  induction ys generalizing x with
  | nil => simp [chainAction, endRapidity]; grind
  | cons y ys ih =>
    simp only [chainAction, endRapidity, ih]
    grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem flat_star_zero (q x : K) (ys : List K) (closed : endRapidity x ys = x) :
    chainAction q x ys = 0 := by
  rw [flat_chain_telescopes, closed]; grind

/-- §12, wedge:step exact reduced interval once the background is fixed. -/
def rawInterval (C a E Z x y : K) : K :=
  C*(y-x)*(2*E+Z+3*a*x*y)/(x*y*(E+a*x*y)^2)

/-- Positive presentation of the mixed three-point defect numerator.
u=a*x*b, v=a*b*y, w=a*x*y. -/
def defectWeight (E Z u v w : K) : K :=
  3*E^2*Z + (E^2+2*E*Z)*(u+v+w) + (2*E+Z)*(u*v+u*w+v*w) + 3*u*v*w

private theorem addPositive {a b:K} (ha : 0 < a) (hb : 0 < b) : 0 < a+b := by grind

private theorem defectWeight_pos {E Z u v w : K}
    (hE : 0 < E) (hZ : 0 < Z) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    0 < defectWeight E Z u v w := by
  unfold defectWeight
  repeat' first | assumption | apply OrderedRing.mul_pos | apply addPositive | apply squarePos | grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
/-- Exact algebraic identity used to clear the three strictly positive denominators. -/
private theorem numerator_identity (C a E Z x b y : K) :
    C*(b-x)*(2*E+Z+3*a*x*b) * (y*(E+a*b*y)^2*(E+a*x*y)^2) +
    C*(y-b)*(2*E+Z+3*a*b*y) * (x*(E+a*x*b)^2*(E+a*x*y)^2) -
    C*(y-x)*(2*E+Z+3*a*x*y) * (b*(E+a*x*b)^2*(E+a*b*y)^2) =
    x*b*y*C*a^2*(b-x)*(y-b)*(y-x)*defectWeight E Z (a*x*b) (a*b*y) (a*x*y) := by
  unfold defectWeight
  grind

/-- §12, wedge:failure: strict non-additivity of the raw interval for every
positive coefficient tuple in any linearly ordered field and every strict triple, not an example.
This proves the finite-cut claim without assuming the mixed derivative sign. -/
theorem raw_insertion_strict {C a E Z x b y : K}
    (hC : 0 < C) (ha : 0 < a) (hE : 0 < E) (hZ : 0 < Z)
    (hx : 0 < x) (hxb : x < b) (hby : b < y) :
    rawInterval C a E Z x y < rawInterval C a E Z x b + rawInterval C a E Z b y := by
  have hb := Std.lt_trans hx hxb
  have hy := Std.lt_trans hb hby
  have hxy := Std.lt_trans hxb hby
  let A := (E+a*x*b)^2
  let B := (E+a*b*y)^2
  let H := (E+a*x*y)^2
  have pA : 0 < A := squarePos (addPositive hE (OrderedRing.mul_pos (OrderedRing.mul_pos ha hx) hb))
  have pB : 0 < B := squarePos (addPositive hE (OrderedRing.mul_pos (OrderedRing.mul_pos ha hb) hy))
  have pH : 0 < H := squarePos (addPositive hE (OrderedRing.mul_pos (OrderedRing.mul_pos ha hx) hy))
  let D := x*b*y*A*B*H
  have pD : 0 < D := by
    unfold D; repeat' first | assumption | apply OrderedRing.mul_pos
  let r₁ := rawInterval C a E Z x b
  let r₂ := rawInterval C a E Z b y
  let r₀ := rawInterval C a E Z x y
  have row₁ : r₁ * (x*b*A) = C*(b-x)*(2*E+Z+3*a*x*b) :=
    Field.div_mul_cancel (Preorder.ne_of_gt (OrderedRing.mul_pos (OrderedRing.mul_pos hx hb) pA))
  have row₂ : r₂ * (b*y*B) = C*(y-b)*(2*E+Z+3*a*b*y) :=
    Field.div_mul_cancel (Preorder.ne_of_gt (OrderedRing.mul_pos (OrderedRing.mul_pos hb hy) pB))
  have row₀ : r₀ * (x*y*H) = C*(y-x)*(2*E+Z+3*a*x*y) :=
    Field.div_mul_cancel (Preorder.ne_of_gt (OrderedRing.mul_pos (OrderedRing.mul_pos hx hy) pH))
  have e : (r₁+r₂-r₀)*D =
      x*b*y*C*a^2*(b-x)*(y-b)*(y-x)*defectWeight E Z (a*x*b) (a*b*y) (a*x*y) := by
    calc
      _ = (r₁*(x*b*A))*(y*B*H) + (r₂*(b*y*B))*(x*A*H) - (r₀*(x*y*H))*(b*A*B) := by
         unfold D; grind
      _ = _ := by rw [row₁,row₂,row₀]; exact numerator_identity C a E Z x b y
  have hp : 0 < (r₁+r₂-r₀)*D := by
    rw [e]
    have h₁ := (toPos).1 hxb
    have h₂ := (toPos).1 hby
    have h₃ := (toPos).1 hxy
    repeat' first | assumption | apply defectWeight_pos | apply OrderedRing.mul_pos | apply squarePos
  exact (toPos).2 (by
    rcases OrderedRing.mul_pos_iff.1 hp with h | h
    · exact h.1
    · have hn := h.2; grind)

/-- Quadratic part of the reduced action in wedge:step, after removal of
the end phases G. The first argument is an interval, not coordinate time. -/
def kinetic (t d : K) : K := d^2/(2*t)

private theorem kinetic_on_leg {t : K} (ht : 0 < t) (p : K) :
    kinetic t (t*p) = t*p^2/2 := by
  have h₂ : 0 < (2:K) := by grind
  have dx := Field.div_mul_cancel (x := (t*p)^2) (Preorder.ne_of_gt (OrderedRing.mul_pos h₂ ht))
  have dy := Field.div_mul_cancel (x := t*p^2) (Preorder.ne_of_gt h₂)
  have one : (t*p)^2/(2*t)*(2*t) = (t*p^2/2)*(2*t) := calc
    _ = (t*p)^2 := dx
    _ = (t*p^2)*t := by grind
    _ = (t*p^2/2)*(2*t) := by rw [← Semiring.mul_assoc, dy]
  have nh := Preorder.ne_of_gt (OrderedRing.mul_pos h₂ ht)
  have inv := Field.mul_inv_cancel nh
  have e := congrArg (· * (2*t)⁻¹) one
  simpa only [kinetic, Semiring.mul_assoc, inv, Semiring.mul_one] using e

/-- Composition at the stationary middle value (same dressed momentum p on
both legs). This identifies the effective parameter as u+v algebraically.
It is not a proof of convergence or normalization of the Gaussian integral. -/
theorem stationary_kinetic_glues {u v : K} (hu : 0 < u) (hv : 0 < v)
    (p : K) : kinetic u (u*p) + kinetic v (v*p) = kinetic (u+v) ((u+v)*p) := by
  rw [kinetic_on_leg hu, kinetic_on_leg hv, kinetic_on_leg (addPositive hu hv)]
  simp only [Field.div_eq_mul_inv]
  grind

/-- A change z of the middle coordinate shifts the two displacements by +z
and −z. The exact excess is z²/(2u)+z²/(2v); in particular the linear terms
cancel rather than being assumed absent. -/
theorem stationary_split_excess {u v : K} (hu : 0 < u) (hv : 0 < v) (p z : K) :
    kinetic u (u*p+z) + kinetic v (v*p-z) - kinetic (u+v) ((u+v)*p) =
    kinetic u z + kinetic v z := by
  rw [← stationary_kinetic_glues hu hv]
  unfold kinetic
  have h₂ : 0 < (2:K) := by grind
  have u' := Field.mul_inv_cancel (Preorder.ne_of_gt (OrderedRing.mul_pos h₂ hu))
  have v' := Field.mul_inv_cancel (Preorder.ne_of_gt (OrderedRing.mul_pos h₂ hv))
  simp only [Field.div_eq_mul_inv]
  grind

/-- The stationary configuration minimizes the glued quadratic action
strictly among displaced internal coordinates. -/
theorem stationary_split_strict {u v z : K} (hu : 0 < u) (hv : 0 < v) (hz : z ≠ 0)
    (p : K) : kinetic (u+v) ((u+v)*p) < kinetic u (u*p+z) + kinetic v (v*p-z) := by
  apply toPos.mpr
  rw [stationary_split_excess hu hv]
  have h₂ : 0 < (2:K) := by grind
  have pos (t : K) (ht : 0<t) : 0 < kinetic t z := by
    rw [kinetic, Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (OrderedRing.sq_pos hz)
      (Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos h₂ ht))
  exact addPositive (pos _ hu) (pos _ hv)

section OnShell
variable {A : Type} [Ring A]

/-- §32.1, rev:ricci and rev:cancel. Gauge-fixed Hessian and open-leg
vertices for a residual-square term. Matrices need not commute. -/
def dressedHess (h b : A) := h + h*b*h
def dressRight (h b r : A) := (1+h*b)*r
def dressLeft (h b l : A) := l*(1+b*h)

/-- The right-inverse of H and left-inverse of K suffice. Neither K and H
nor B and H are interchanged. This is a contracted algebraic result, not a
proof of regularity of a distributional inverse. -/
theorem open_leg_response (h b hi ki r : A) (hh : h*hi=1)
    (hk : ki*dressedHess h b=1) :
    ki*dressRight h b r = hi*r := by
  have factor : dressedHess h b = (1+h*b)*h := by
    simp only [dressedHess, Semiring.right_distrib, Semiring.one_mul]
  have reduce : ki*(1+h*b) = hi := calc
    ki*(1+h*b) = ki*(1+h*b)*(h*hi) := by rw [hh, Semiring.mul_one]
    _ = (ki*((1+h*b)*h))*hi := by simp only [Semiring.mul_assoc]
    _ = hi := by rw [← factor, hk, Semiring.one_mul]
  simp only [dressRight, ← Semiring.mul_assoc, reduce]

/-- The exchanged contraction equals its original value plus precisely
one copy of the residual-square contact term, in each partition. -/
theorem exchange_split (h b hi ki l r : A) (hh : h*hi=1)
    (hk : ki*dressedHess h b=1) :
    dressLeft h b l*(ki*dressRight h b r) = l*(hi*r)+l*(b*r) := by
  rw [open_leg_response h b hi ki r hh hk]
  have m : (1+b*h)*hi = hi+b := by
    rw [Semiring.right_distrib, Semiring.one_mul, Semiring.mul_assoc, hh, Semiring.mul_one]
  calc
    _ = l*(((1+b*h)*hi)*r) := by simp only [dressLeft, Semiring.mul_assoc]
    _ = _ := by rw [m, Semiring.right_distrib, Semiring.left_distrib]

/-- Adding the induced quartic contact and subtracting the full dressed
exchange restores the original contact-minus-exchange. Using the undressed
vertex with dressed propagator is not this prescription. -/
theorem quartic_tree_cancellation (h b hi ki l r contact : A) (hh : h*hi=1)
    (hk : ki*dressedHess h b=1) :
    (contact+l*(b*r)) - dressLeft h b l*(ki*dressRight h b r) =
    contact - l*(hi*r) := by
  rw [exchange_split h b hi ki l r hh hk]
  grind
end OnShell

#print axioms future_path_increases
#print axioms no_future_cycle
#print axioms internal_centroid_rise
#print axioms upper_cube_centroid_rise
#print axioms simultaneous_timelike_normals
#print axioms centroid_clock_rises
#print axioms centroid_graph_acyclic
#print axioms flat_chain_telescopes
#print axioms flat_star_zero
#print axioms raw_insertion_strict
#print axioms stationary_kinetic_glues
#print axioms stationary_split_excess
#print axioms stationary_split_strict
#print axioms open_leg_response
#print axioms exchange_split
#print axioms quartic_tree_cancellation

end SAQG.Sixth.CutGluing
