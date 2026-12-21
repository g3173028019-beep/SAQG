import Std

/-!
# One-port spectral deficit for a finite moving support
Sixth-edition long paper, `org:T` and the paragraph after `org:I`.
Work in a real orthonormal eigenbasis of the given finite self-adjoint H.
An entry carries a first-order eigenvalue h, weight w=|⟨e,i⟩|², and
the resolvent factor b=(h²+λ)⁻¹. Repeated eigenvalues are permitted.
The Lean ring identity is polynomial in these inputs: it suffices that
b*(h²+λ)=1. We do not formalize the spectral theorem as part of this file.
-/
set_option autoImplicit false
namespace SAQG.Lane3.Spectrum
universe u
open Lean.Grind
variable {R : Type u} [CommRing R]
structure Atom (R : Type u) where
  h : R
  w : R
  b : R

def sum (f : Atom R → R) : List (Atom R) → R
  | [] => 0
  | x::xs => f x + sum f xs

def weight := sum (R:=R) Atom.w
def beta := sum (R:=R) (fun t => t.w*t.b)
def alpha := sum (R:=R) (fun t => t.w*t.b*t.h)
def second := sum (R:=R) (fun t => t.w*t.b*t.h*t.h)
def T (lam : R) (xs : List (Atom R)) : R := alpha xs*alpha xs + lam*beta xs*beta xs

def localGap (x y : Atom R) : R := x.w*x.b*(y.w*y.b)*((x.h-y.h)^2)
def gaps : List (Atom R) → R
 | [] => 0
 | x::xs => sum (localGap x) xs + gaps xs

def valid (lam : R) (x : Atom R) : Prop := x.b*(x.h*x.h+lam)=1

private theorem moments (lam : R) (xs : List (Atom R))
    (hv : ∀ x ∈ xs, valid lam x) : second xs + lam*beta xs = weight xs := by
  induction xs with
  | nil => simp only [second,weight,beta,sum]; grind
  | cons x xs ih =>
    have hx := hv x (by simp)
    have ht := ih (by grind)
    change x.b * (x.h * x.h + lam) = 1 at hx
    change x.w*x.b*x.h*x.h + second xs + lam*(x.w*x.b+beta xs) = x.w + weight xs
    grind

private theorem rowGaps (x : Atom R) (xs : List (Atom R)) :
    sum (localGap x) xs = x.w*x.b*(x.h*x.h*beta xs - 2*x.h*alpha xs + second xs) := by
  induction xs with
  | nil => simp only [sum,alpha,beta,second]; grind
  | cons y xs ih =>
    change localGap x y + sum (localGap x) xs =
      x.w*x.b*(x.h*x.h*(y.w*y.b+beta xs) - 2*x.h*(y.w*y.b*y.h+alpha xs) +
                (y.w*y.b*y.h*y.h+second xs))
    rw [ih]; simp only [localGap]; grind

/-- Exact unnormalized variance, with each unordered pair counted once. -/
theorem resolvent_variance (lam : R) (xs : List (Atom R))
    (hv : ∀ x ∈ xs, valid lam x) :
    weight xs*beta xs - T lam xs = gaps xs := by
  induction xs with
  | nil => simp [weight,beta,T,alpha,gaps,sum]; grind
  | cons x xs ih =>
    have hx := hv x (by simp)
    have tailValid : ∀ z ∈ xs, valid lam z := by grind
    have ht := ih tailValid
    have hm := moments lam xs tailValid
    change x.b * (x.h*x.h+lam)=1 at hx
    unfold T at ht
    change (x.w + weight xs)*(x.w*x.b+beta xs) -
      ((x.w*x.b*x.h+alpha xs)*(x.w*x.b*x.h+alpha xs) +
       lam*(x.w*x.b+beta xs)*(x.w*x.b+beta xs)) =
       sum (localGap x) xs + gaps xs
    rw [rowGaps]
    grind

theorem normalized_deficit (lam : R) (xs : List (Atom R))
    (hv : ∀ x ∈ xs, valid lam x) (norm : weight xs=1) :
    beta xs - T lam xs = gaps xs := by
  have h:=resolvent_variance lam xs hv
  rw [norm,Semiring.one_mul] at h
  exact h

section Positivity
open Std
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem gap_nonneg (x y : Atom R) (xw : 0 ≤ x.w) (xb : 0 ≤ x.b)
    (yw : 0 ≤ y.w) (yb : 0 ≤ y.b) : 0 ≤ localGap x y :=
  OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg xw xb)
    (OrderedRing.mul_nonneg yw yb)) OrderedRing.sq_nonneg

private theorem sum_nonneg (f : Atom R → R) (xs : List (Atom R)) (h : ∀ y ∈ xs, 0 ≤ f y) :
    0 ≤ sum f xs := by
  induction xs with
  | nil => simp only [sum]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (by grind)
    change 0 ≤ f x + sum f xs
    grind

private theorem gapSum_nonneg (xs : List (Atom R)) (h : ∀ x ∈ xs, 0 ≤ x.w ∧ 0 ≤ x.b) :
    0 ≤ gaps xs := by
  induction xs with
  | nil => simp only [gaps]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have htail : ∀ y ∈ xs, 0 ≤ y.w ∧ 0 ≤ y.b := by grind
    have ht := ih htail
    have hr := sum_nonneg (localGap x) xs (fun y hy => gap_nonneg x y hx.1 hx.2
      (htail y hy).1 (htail y hy).2)
    change 0 ≤ sum (localGap x) xs + gaps xs
    grind

/-- The paper's T≤β for any finite spectral table with normalized nonnegative
weights, including zero-weight and degenerate eigenvalues. -/
theorem transfer_le_beta (lam : R) (xs : List (Atom R)) (hv : ∀ x ∈ xs, valid lam x)
    (norm : weight xs=1) (positive : ∀ x ∈ xs, 0 ≤ x.w ∧ 0 ≤ x.b) :
    T lam xs ≤ beta xs := by
  have hd := normalized_deficit lam xs hv norm
  have hg := gapSum_nonneg xs positive
  grind

private theorem rowZero (f : Atom R → R) (xs : List (Atom R)) (pos : ∀ z ∈ xs, 0 ≤ f z) :
    sum f xs = 0 ↔ ∀ z ∈ xs, f z = 0 := by
  induction xs with
  | nil => simp [sum]
  | cons y ys ih =>
    have py := pos y (by simp)
    have hp : ∀ z ∈ ys, 0 ≤ f z := by grind
    have py2 := sum_nonneg f ys hp
    have recY := ih hp
    simp only [sum,List.mem_cons]
    grind

private theorem gap_zero (x y : Atom R) (xw : 0 ≤ x.w) (xb : 0 < x.b)
    (yw : 0 ≤ y.w) (yb : 0 < y.b) :
    localGap x y = 0 ↔ (0 < x.w → 0 < y.w → x.h=y.h) := by
  constructor
  · intro hz px py
    apply Classical.byContradiction; intro hn
    have ne : x.h-y.h ≠ 0 := by grind
    have h := OrderedRing.mul_pos
      (OrderedRing.mul_pos (OrderedRing.mul_pos px xb) (OrderedRing.mul_pos py yb))
      (OrderedRing.sq_pos ne)
    change 0 < localGap x y at h
    grind
  · intro h
    by_cases ax : 0 < x.w
    · by_cases ay : 0 < y.w
      · have he := h ax ay; simp only [localGap]; grind
      · have he : y.w=0 := by grind
        simp only [localGap]; grind
    · have he : x.w=0 := by grind
      simp only [localGap]; grind

def singleSupport (xs : List (Atom R)) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, 0 < x.w → 0 < y.w → x.h=y.h

private theorem gaps_zero_iff (xs : List (Atom R)) (hp : ∀ x ∈ xs, 0 ≤ x.w ∧ 0 < x.b) :
    gaps xs = 0 ↔ singleSupport xs := by
  induction xs with
  | nil => simp [gaps,singleSupport]
  | cons x xs ih =>
    have hx := hp x (by simp)
    have ht : ∀ y ∈ xs, 0 ≤ y.w ∧ 0 < y.b := by grind
    have htn : ∀ y ∈ xs, 0 ≤ y.w ∧ 0 ≤ y.b := by grind
    have hr : ∀ y ∈ xs, 0 ≤ localGap x y := by
      intro y hy; have hy' := ht y hy
      apply gap_nonneg <;> grind
    have hc := ih ht
    have hgr := sum_nonneg (localGap x) xs hr
    have hgt := gapSum_nonneg xs htn
    have hzr := rowZero (localGap x) xs hr
    have cond : ∀ y ∈ xs, localGap x y = 0 ↔ (0 < x.w → 0 < y.w → x.h=y.h) :=
      fun y hy => gap_zero x y hx.1 hx.2 (ht y hy).1 (ht y hy).2
    change sum (localGap x) xs + gaps xs = 0 ↔ singleSupport (x::xs)
    simp only [singleSupport,List.mem_cons] at hc ⊢
    constructor
    · intro h u hu v hv hu' hv'
      have hrow : ∀ y ∈ xs, localGap x y = 0 := hzr.mp (by grind)
      have htail := hc.mp (show gaps xs=0 by grind)
      rcases hu with rfl|hu <;> rcases hv with rfl|hv
      · rfl
      · exact (cond v hv).mp (hrow v hv) hu' hv'
      · exact ((cond u hu).mp (hrow u hu) hv' hu').symm
      · exact htail u hu v hv hu' hv'
    · intro h
      have hrow : ∀ y ∈ xs, localGap x y = 0 :=
        fun y hy => (cond y hy).mpr (h x (.inl rfl) y (.inr hy))
      have htail := hc.mpr (fun u hu v hv => h u (.inr hu) v (.inr hv))
      rw [hzr.mpr hrow, htail]; grind

/-- Sharp equality criterion. Distinct occupied eigenvectors of the same
degenerate eigenspace do not cause strictness: only distinct occupied masses do. -/
theorem transfer_eq_iff_singleSupport (lam : R) (xs : List (Atom R))
    (hv : ∀ x ∈ xs, valid lam x) (norm : weight xs=1)
    (hp : ∀ x ∈ xs, 0 ≤ x.w ∧ 0 < x.b) :
    T lam xs = beta xs ↔ singleSupport xs := by
  have hd := normalized_deficit lam xs hv norm
  have hg := gaps_zero_iff xs hp
  grind

end Positivity
end SAQG.Lane3.Spectrum
#print axioms SAQG.Lane3.Spectrum.resolvent_variance
#print axioms SAQG.Lane3.Spectrum.normalized_deficit
#print axioms SAQG.Lane3.Spectrum.transfer_le_beta

#print axioms SAQG.Lane3.Spectrum.transfer_eq_iff_singleSupport
