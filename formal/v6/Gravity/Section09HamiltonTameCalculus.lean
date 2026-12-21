import Gravity.Section09HamiltonExternal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Types of the cited ordinary tame-calculus dependencies. These
types refer to literal periodic C-infinity fields on the normalized
four-torus, not unrestricted assignments to Fourier slots. No
SAQG-specific forward or inverse map is assumed tame here. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09

abbrev TorusCover := Fin 4→ℝ
def torusLattice (k : Fin 4→ℤ) : TorusCover := fun i=>k i
def unitCell : Set TorusCover := Icc 0 1
abbrev JetSlot (I : Type*) := Option (Fin 4) × I
def coverAxis (i : Fin 4) : TorusCover := fun j=>if j=i then 1 else 0

def realFieldCk {I : Type*} [Fintype I] (k : ℕ) (f : TorusCover→I→ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (j : ℕ) (x : TorusCover), j≤k ∧ x∈unitCell ∧
    r=‖iteratedFDeriv ℝ j f x‖}

def GradeComparison {A : Type*} (p q : ℕ→A→ℝ) : Prop :=
  (∃ b d : ℕ,∀ k≥b,∃ C : ℝ,0<C ∧ ∀ x,p k x≤C*q (k+d) x) ∧
  (∃ b d : ℕ,∀ k≥b,∃ C : ℝ,0<C ∧ ∀ x,q k x≤C*p (k+d) x)

/-- Carrier and actual classical topology readback for finite-vector
smooth torus fields. A model need not be the complex Fourier encoding.
The grading agreement is an explicit premise, not an assertion that
a pseudo-norm on finitely many modes gives the Fréchet topology. -/
structure RealTorusCinf (I A : Type*) [Fintype I] [AddCommGroup A] [Module ℝ A]
    [UniformSpace A] where
  graded : TameFrechetGrade A
  read : A→ₗ[ℝ](TorusCover→I→ℝ)
  separate : Function.Injective read
  smooth : ∀ a,ContDiff ℝ ∞ (read a)
  periodic : ∀ a x k,read a (x+torusLattice k)=read a x
  realizesAll : ∀ f : TorusCover→I→ℝ,ContDiff ℝ ∞ f →
    (∀ x k,f (x+torusLattice k)=f x)→ ∃ a,read a=f
  gradesAgree : GradeComparison (fun k=>graded.seminorms k) (fun k a=>realFieldCk k (read a))

def RealTorusCinf.grade {I A : Type*} [Fintype I] [AddCommGroup A] [Module ℝ A]
    [UniformSpace A] (S : RealTorusCinf I A) : ℕ→A→ℝ :=
  fun k=>S.graded.seminorms k

def actualFirstJet {I : Type*} [Fintype I] (f : TorusCover→I→ℝ)
    (x : TorusCover) : JetSlot I→ℝ
  | (none,a) => f x a
  | (some j,a) => fderiv ℝ f x (coverAxis j) a

section Coefficients
variable {I J : Type*} [Fintype I] [Fintype J]
variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup B] [Module ℝ B] [UniformSpace B]

/-- Smooth periodic finite-order coefficient on the actual joint jet
domain, with a common compact range over this open section chart. -/
structure FirstJetCoefficient
    (S : RealTorusCinf I A) (T : RealTorusCinf J B) (U : Set A) (f : A→B) where
  coeff : TorusCover×(JetSlot I→ℝ)→J→ℝ
  domain : Set (TorusCover×(JetSlot I→ℝ))
  compactRange : Set (TorusCover×(JetSlot I→ℝ))
  openDomain : IsOpen domain
  smoothCoeff : ContDiffOn ℝ ∞ coeff domain
  rangeCompact : IsCompact compactRange
  rangeInside : compactRange⊆domain
  deckDomain : ∀ k x a, (x+torusLattice k,a)∈domain ↔ (x,a)∈domain
  deckCoeff : ∀ k x a,(x,a)∈domain → coeff (x+torusLattice k,a)=coeff (x,a)
  actualDomain : ∀ a∈U,∀ x,(x,actualFirstJet (S.read a) x)∈domain
  actualRange : ∀ a∈U,∀ x∈unitCell,(x,actualFirstJet (S.read a) x)∈compactRange
  formula : ∀ a∈U,∀ x,T.read (f a) x=coeff (x,actualFirstJet (S.read a) x)

/-- Classical compact-base nonlinear differential-operator theorem,
here for actual finite vector fields and differential order at most
one. It includes finite smooth pointwise coefficient evaluation. -/
def StandardFirstJetTame (S : RealTorusCinf I A) (T : RealTorusCinf J B) : Prop :=
  ∀ (U : Set A) (f : A→B),IsOpen U→ FirstJetCoefficient S T U f →
    SmoothTameOn S.grade T.grade U f

end Coefficients

section Closure
variable {A B C : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
  [AddCommGroup B] [Module ℝ B] [TopologicalSpace B]
  [AddCommGroup C] [Module ℝ C] [TopologicalSpace C]

def StandardTamePair (p : ℕ→A→ℝ) (q : ℕ→B→ℝ) (r : ℕ→C→ℝ) : Prop :=
  ∀ (U : Set A) (f : A→B) (g : A→C),IsOpen U→
    SmoothTameOn p q U f→SmoothTameOn p r U g→
      SmoothTameOn p (productGrade q r) U (fun x=>(f x,g x))

def StandardTameChain (p : ℕ→A→ℝ) (q : ℕ→B→ℝ) (r : ℕ→C→ℝ) : Prop :=
  ∀ (U : Set A) (V : Set B) (f : A→B) (g : B→C),IsOpen U→IsOpen V→MapsTo f U V→
    SmoothTameOn p q U f→SmoothTameOn q r V g→SmoothTameOn p r U (g ∘ f)

theorem smoothTameOn_congrOn (p : ℕ→A→ℝ) (q : ℕ→B→ℝ) (U : Set A) {f g : A→B}
    (equal : EqOn f g U) (fTame : SmoothTameOn p q U f) : SmoothTameOn p q U g := by
  obtain ⟨J,J0,cont,diff,est⟩ := fTame
  exact ⟨J,fun x hx v=>(J0 x hx v).trans (equal hx),cont,diff,est⟩

end Closure

section Deck
variable {I : Type*} [Fintype I]
variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup B] [Module ℝ B] [UniformSpace B]

/-- The axial chart is expressed by actual displacement from the
identity on the cover, never by composing unrelated Fourier samples. -/
def actualDeckAdvance (S : RealTorusCinf (Fin 4) B) (b : B) (q : TorusCover) : TorusCover :=
  q+S.read b q

theorem original_actual_deck_advance_equivariant (S : RealTorusCinf (Fin 4) B)
    (b : B) (q : TorusCover) (k : Fin 4→ℤ) :
    actualDeckAdvance S b (q+torusLattice k)=actualDeckAdvance S b q+torusLattice k := by
  unfold actualDeckAdvance
  rw [S.periodic]
  abel

/-- The standard compact-torus mapping-space composition theorem,
restricted to the original lift of a degree-one map. -/
def StandardDeckComposition (S : RealTorusCinf I A) (D : RealTorusCinf (Fin 4) B) : Prop :=
  ∀ (U : Set (A×B)) (f : A×B→A),IsOpen U →
    (∀ z∈U,∀ x,S.read (f z) x=S.read z.1 (actualDeckAdvance D z.2 x)) →
    SmoothTameOn (productGrade S.grade D.grade) S.grade U f

/-- Standard tame inversion in a chart of compact-torus
diffeomorphisms. Exact inverse readback and the open admissible
diffeomorphism domain are required; no inverse is produced by an axiom
inside this SAQG development. -/
def StandardDeckInversion (D : RealTorusCinf (Fin 4) B) : Prop :=
  ∀ (U : Set B) (inv : B→B),IsOpen U →
    (∀ z∈U,Function.LeftInverse (actualDeckAdvance D (inv z)) (actualDeckAdvance D z) ∧
      Function.RightInverse (actualDeckAdvance D (inv z)) (actualDeckAdvance D z)) →
    SmoothTameOn D.grade D.grade U inv

end Deck

section Superposition
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
variable {A B C : Type*} [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup B] [Module ℝ B] [UniformSpace B]
  [AddCommGroup C] [Module ℝ C] [UniformSpace C]

/-- Order-zero pointwise superposition from two finite field blocks,
including finite sums, cutoff products and fixed reindexing. -/
structure PairCoefficient
    (S : RealTorusCinf I A) (T : RealTorusCinf J B) (V : RealTorusCinf K C)
    (U : Set (A×B)) (f : A×B→C) (kernel : (I→ℝ)×(J→ℝ)→K→ℝ) where
  domain : Set ((I→ℝ)×(J→ℝ))
  compactRange : Set ((I→ℝ)×(J→ℝ))
  openDomain : IsOpen domain
  smoothCoeff : ContDiffOn ℝ ∞ kernel domain
  rangeCompact : IsCompact compactRange
  rangeInside : compactRange⊆domain
  actualRange : ∀ z∈U,∀ x,(S.read z.1 x,T.read z.2 x)∈compactRange
  formula : ∀ z∈U,∀ x,V.read (f z) x=kernel (S.read z.1 x,T.read z.2 x)

def StandardPairSuperposition (S : RealTorusCinf I A) (T : RealTorusCinf J B)
    (V : RealTorusCinf K C) : Prop :=
  ∀ (U : Set (A×B)) (f : A×B→C) (kernel : (I→ℝ)×(J→ℝ)→K→ℝ),IsOpen U→
    PairCoefficient S T V U f kernel→
    SmoothTameOn (productGrade S.grade T.grade) V.grade U f

end Superposition
#print axioms smoothTameOn_congrOn
#print axioms original_actual_deck_advance_equivariant
end SAQG.Sections.Gravity.Hamilton09

