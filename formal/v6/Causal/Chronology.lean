import Std
/-! Constructive mesh chronologies for the sixth-edition SAQG long manuscript,
    §8.3 and §12.1, commit 45f0de419440aa86d08b2ddceabcf7a812ec4e9f. -/
namespace SAQG.Causal

inductive FuturePath {C : Type u} (cross : C → C → Prop) : C → C → Prop
  | single {a b} : cross a b → FuturePath cross a b
  | extend {a b c} : FuturePath cross a b → cross b c → FuturePath cross a c

/-- Usable interface for region gluing and return tests. This certifies the
finite graph's future order, and says nothing about an exact continuum cone. -/
structure ChronologicalSystem (C : Type u) (T : Type v) where
  edge : C → C → Prop
  clock : C → T
  earlier : T → T → Prop
  trans : ∀ {x y z}, earlier x y → earlier y z → earlier x z
  irrefl : ∀ x, ¬ earlier x x
  localRise : ∀ {a b}, edge a b → earlier (clock a) (clock b)

theorem ChronologicalSystem.path_rises {C : Type u} {T : Type v}
    (S : ChronologicalSystem C T) {a b : C} (P : FuturePath S.edge a b) :
    S.earlier (S.clock a) (S.clock b) := by
  induction P with
  | single h => exact S.localRise h
  | extend _ h ih => exact S.trans ih (S.localRise h)

theorem ChronologicalSystem.no_cycle {C : Type u} {T : Type v}
    (S : ChronologicalSystem C T) (a : C) : ¬ FuturePath S.edge a a :=
  fun h => S.irrefl _ (S.path_rises h)

theorem ChronologicalSystem.no_bidirectional_paths {C : Type u} {T : Type v}
    (S : ChronologicalSystem C T) {a b : C}
    (P : FuturePath S.edge a b) (Q : FuturePath S.edge b a) : False :=
  S.irrefl _ (S.trans (S.path_rises P) (S.path_rises Q))

inductive Axis | a | b | c | d deriving DecidableEq, Repr

def injective {A B : Type} (f : A → B) : Prop := ∀ ⦃a b⦄, f a = f b → a = b

/-- A simplex of the Freudenthal triangulation: one integer cube address
and a permutation of the four ranks zero through three. -/
structure LatticeSimplex where
  cube : Axis → Int
  rank : Axis → Fin 4
  distinct : injective rank

namespace LatticeSimplex

def swapIndex (i j k : Axis) : Axis := if k=i then j else if k=j then i else k

private theorem swapIndex_twice (i j k : Axis) : swapIndex i j (swapIndex i j k) = k := by
  cases i <;> cases j <;> cases k <;> decide

def swap (s : LatticeSimplex) (i j : Axis) : LatticeSimplex :=
  ⟨s.cube, fun k => s.rank (swapIndex i j k), by
    intro u w h
    exact (by simpa only [swapIndex_twice] using congrArg (swapIndex i j) (s.distinct h))⟩

def advanceRank (r : Fin 4) : Fin 4 := r+1

private theorem advanceRank_injective : injective advanceRank := by
  intro a b h
  have hh := congrArg Fin.val h
  simp [advanceRank, Fin.val_add] at hh
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  omega

/-- The neighboring simplex across the upper cube facet normal to i. -/
def acrossUpper (s : LatticeSimplex) (i : Axis) : LatticeSimplex :=
  ⟨fun j => s.cube j + if j=i then 1 else 0, advanceRank ∘ s.rank, by
    intro u w h
    exact s.distinct (advanceRank_injective h)⟩

/-- Integer coordinate of the centroid scaled by five. -/
def c5 (s : LatticeSimplex) (i : Axis) : Int :=
  5*s.cube i + (s.rank i).val + 1

theorem swap_c5 (s : LatticeSimplex) (i j : Axis)
    (adj : (s.rank i).val = (s.rank j).val + 1) (k : Axis) :
    (s.swap i j).c5 k = s.c5 k - (if k=i then 1 else 0) + (if k=j then 1 else 0) := by
  have nij : i ≠ j := by
    intro h
    subst j
    omega
  by_cases ki : k = i
  · subst k
    simp [c5, swap, swapIndex, nij]
    omega
  · by_cases kj : k = j
    · subst k
      simp [c5, swap, swapIndex, Ne.symm nij]
      omega
    · simp [c5, swap, swapIndex, ki, kj]

theorem upper_c5 (s : LatticeSimplex) (i : Axis) (hi : s.rank i = 3) (k : Axis) :
    (s.acrossUpper i).c5 k = s.c5 k + 1 + (if k=i then 1 else 0) := by
  unfold c5 acrossUpper advanceRank
  simp only [Function.comp_apply, Fin.val_add]
  by_cases h : k = i
  · subst k
    simp [hi]
    omega
  · have ne3 : (s.rank k).val ≠ 3 := by
      intro he
      have hh : s.rank k = s.rank i := by apply Fin.ext; rw [hi]; exact he
      exact h (s.distinct hh)
    have hk := (s.rank k).isLt
    simp [h]
    omega
end LatticeSimplex

section Clock
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
    [Std.IsLinearOrder K] [OrderedRing K]
attribute [local instance] Ring.intCast

/-- Positive and pairwise-distinct tilt components orient all facets. -/
structure Tilt (K : Type) [LT K] [OfNat K 0] where
  coeff : Axis → K
  pos : ∀ i, 0 < coeff i
  distinct : injective coeff

def weighted (v : Axis → K) (p : Axis → K) : K :=
  v .a*p .a + v .b*p .b + v .c*p .c + v .d*p .d

def cubeClock (v : Tilt K) (s : LatticeSimplex) : K :=
  weighted v.coeff (fun i => (s.c5 i : K))

inductive CubeCrossing (v : Tilt K) : LatticeSimplex → LatticeSimplex → Prop
  | internal (s : LatticeSimplex) (i j : Axis)
      (adj : (s.rank i).val = (s.rank j).val+1) (future : v.coeff i < v.coeff j) :
      CubeCrossing v s (s.swap i j)
  | upper (s : LatticeSimplex) (i : Axis) (top : s.rank i=3) :
      CubeCrossing v s (s.acrossUpper i)

omit [LE K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
private theorem swap_clock (v : Tilt K) (s : LatticeSimplex) (i j : Axis)
    (adj : (s.rank i).val = (s.rank j).val+1) :
    cubeClock v (s.swap i j) = cubeClock v s - v.coeff i + v.coeff j := by
  unfold cubeClock weighted
  simp only [s.swap_c5 i j adj, Ring.intCast_sub, Ring.intCast_add]
  cases i <;> cases j <;> simp <;> grind

omit [LE K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
private theorem upper_clock (v : Tilt K) (s : LatticeSimplex) (i : Axis)
    (top : s.rank i=3) :
    cubeClock v (s.acrossUpper i) =
      cubeClock v s + v.coeff .a + v.coeff .b + v.coeff .c + v.coeff .d + v.coeff i := by
  unfold cubeClock weighted
  simp only [s.upper_c5 i top, Ring.intCast_add]
  cases i <;> simp <;> grind

theorem cube_crossing_rises (v : Tilt K) {a b : LatticeSimplex} (h : CubeCrossing v a b) :
    cubeClock v a < cubeClock v b := by
  cases h with
  | internal i j adj future =>
    rw [swap_clock v a i j adj]
    grind
  | upper i top =>
    rw [upper_clock v a i top]
    have h₁ := v.pos .a
    have h₂ := v.pos .b
    have h₃ := v.pos .c
    have h₄ := v.pos .d
    have hi := v.pos i
    grind

def cubeChronology (v : Tilt K) : ChronologicalSystem LatticeSimplex K :=
  ⟨CubeCrossing v, cubeClock v, (· < ·), (fun h h' => Std.lt_trans h h'),
    Preorder.lt_irrefl, cube_crossing_rises v⟩

end Clock

#print axioms ChronologicalSystem.no_cycle
#print axioms LatticeSimplex.swap_c5
#print axioms LatticeSimplex.upper_c5
#print axioms cube_crossing_rises
#print axioms cubeChronology
end SAQG.Causal
