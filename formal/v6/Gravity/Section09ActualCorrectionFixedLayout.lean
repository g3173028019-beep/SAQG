import Gravity.Section09ActualCorrectionFixedKernel
import Gravity.MaterialActualTameJointNative
import Mathlib.Data.List.Forall2

/-! A fixed physical coefficient layout for the already verified native
operator compiler. It matches the literal original term list after its
actual product-rule expansion; only the coefficients read the current
immersion. This is a readback theorem, not a new tame estimate. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialSecondJets
open MaterialLinearExpression
variable {H E I J : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive FixedCorrectionLayout (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (I : Type*) where
  | zero
  | slot (j : I)
  | add (L R : FixedCorrectionLayout E I)
  | scale (r : ℕ) (K : FixedCorrectionKernel E r) (L : FixedCorrectionLayout E I)
  | diff (i : Fin 4) (L : FixedCorrectionLayout E I)

namespace FixedCorrectionLayout

def Matches (d : Fin 4→H) (X : H→E) (O : Set H) :
    FixedCorrectionLayout E I → MaterialLinearExpression H I → Prop
  | .zero,.zero => True
  | .slot k,.slot j => k=j
  | .add L R,.add A B => Matches d X O L A ∧ Matches d X O R B
  | .scale _ K L,.scale f A => K.Registers d X O f ∧ Matches d X O L A
  | .diff i L,.diff v A => d i=v ∧ Matches d X O L A
  | _,_ => False

def relabel (f : I→J) : FixedCorrectionLayout E I → FixedCorrectionLayout E J
  | .zero => .zero
  | .slot i => .slot (f i)
  | .add L R => .add (relabel f L) (relabel f R)
  | .scale r K L => .scale r K (relabel f L)
  | .diff i L => .diff i (relabel f L)

theorem matches_relabel (d : Fin 4→H) (X : H→E) (O : Set H) (f : I→J)
    {L : FixedCorrectionLayout E I} {A : MaterialLinearExpression H I} (h : Matches d X O L A) :
    Matches d X O (relabel f L) (MaterialLinearExpression.relabel f A) := by
  induction L generalizing A with
  | zero =>
    cases A with
    | zero => exact True.intro
    | _ => exact False.elim h
  | slot i =>
    cases A with
    | slot j => exact congrArg f (show i=j from h)
    | _ => exact False.elim h
  | add L R hL hR =>
    cases A with
    | add A B => exact ⟨hL h.1,hR h.2⟩
    | _ => exact False.elim h
  | scale r K L hL =>
    cases A with
    | scale g A => exact ⟨h.1,hL h.2⟩
    | _ => exact False.elim h
  | diff i L hL =>
    cases A with
    | diff v A => exact ⟨h.1,hL h.2⟩
    | _ => exact False.elim h

def finSum : (n : ℕ) → (Fin n→FixedCorrectionLayout E I) → FixedCorrectionLayout E I
  | 0,_ => .zero
  | n+1,L => .add (L 0) (finSum n (L ∘ Fin.succ))

theorem matches_finSum (d : Fin 4→H) (X : H→E) (O : Set H) (n : ℕ)
    (L : Fin n→FixedCorrectionLayout E I) (A : Fin n→MaterialLinearExpression H I)
    (h : ∀ i,Matches d X O (L i) (A i)) :
    Matches d X O (finSum n L) (MaterialLinearExpression.finSum n A) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨h 0,ih (L ∘ Fin.succ) (A ∘ Fin.succ) (fun i=>h i.succ)⟩

structure Term (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (I : Type*) where
  r : ℕ
  coeff : FixedCorrectionKernel E r
  slot : I
  word : List (Fin 4)

def Term.Matches (d : Fin 4→H) (X : H→E) (O : Set H) (p : Term E I) (t : NativeCorrectionTerm H I) : Prop :=
  p.slot=t.slot ∧ p.word.map d=t.word ∧ p.coeff.Registers d X O t.coeff

def Term.scale (r : ℕ) (K : FixedCorrectionKernel E r) (t : Term E I) : Term E I :=
  ⟨max r t.r,K.multiply t.coeff,t.slot,t.word⟩

def Term.diff (i : Fin 4) (t : Term E I) : List (Term E I) :=
  [⟨t.r+1,t.coeff.takePartial i,t.slot,t.word⟩,⟨t.r,t.coeff,t.slot,i::t.word⟩]

def terms : FixedCorrectionLayout E I→List (Term E I)
  | .zero=>[]
  | .slot j=>[⟨0,FixedCorrectionKernel.const 1,j,[]⟩]
  | .add L R=>terms L ++ terms R
  | .scale r K L=>(terms L).map (Term.scale r K)
  | .diff i L=>(terms L).flatMap (Term.diff i)

private theorem match_scale_terms (d : Fin 4→H) (X : H→E) (O : Set H)
    (r : ℕ) (K : FixedCorrectionKernel E r) (f : H→ℝ) (reg : K.Registers d X O f)
    {L : List (Term E I)} {A : List (NativeCorrectionTerm H I)}
    (h : List.Forall₂ (Term.Matches d X O) L A) :
    List.Forall₂ (Term.Matches d X O) (L.map (Term.scale r K)) (A.map (nativeCorrectionTermScale f)) := by
  induction h with
  | nil => exact .nil
  | @cons p t L A R _ ih =>
    exact .cons ⟨R.1,R.2.1,K.multiply_registers p.coeff reg R.2.2⟩ ih

private theorem match_diff_terms (d : Fin 4→H) (X : H→E) {O : Set H}
    (o : IsOpen O) (x : ContDiffOn ℝ ∞ X O) (i : Fin 4)
    {L : List (Term E I)} {A : List (NativeCorrectionTerm H I)}
    (h : List.Forall₂ (Term.Matches d X O) L A) :
    List.Forall₂ (Term.Matches d X O) (L.flatMap (Term.diff i)) (A.flatMap (nativeCorrectionTermDiff (d i))) := by
  induction h with
  | nil => exact .nil
  | @cons p t L A R _ ih =>
    refine .cons ⟨R.1,R.2.1,p.coeff.partial_registers R.2.2 o x i⟩ (.cons ?_ ih)
    exact ⟨R.1,by simp only [List.map_cons,R.2.1],R.2.2⟩

theorem original_fixed_layout_reads_expanded_source (d : Fin 4→H) (X : H→E) {O : Set H}
    (o : IsOpen O) (x : ContDiffOn ℝ ∞ X O) {L : FixedCorrectionLayout E I} {A : MaterialLinearExpression H I}
    (h : Matches d X O L A) :
    List.Forall₂ (Term.Matches d X O) (terms L) (actualCorrectionExpand A) := by
  induction L generalizing A with
  | zero => cases A <;> first | exact .nil | exact False.elim h
  | slot i =>
    cases A with
    | slot j => exact .cons ⟨h,rfl,FixedCorrectionKernel.const_registers 1 d X O⟩ .nil
    | _ => exact False.elim h
  | add L R hL hR =>
    cases A with
    | add A B => exact List.rel_append (hL h.1) (hR h.2)
    | _ => exact False.elim h
  | scale r K L ih =>
    cases A with
    | scale f A => exact match_scale_terms d X O r K f h.1 (ih h.2)
    | _ => exact False.elim h
  | diff i L ih =>
    cases A with
    | diff v A =>
      have e : d i=v := h.1
      subst v
      exact match_diff_terms d X o x i (ih h.2)
    | _ => exact False.elim h

#print axioms original_fixed_layout_reads_expanded_source
end FixedCorrectionLayout
end SAQG.Sections.Gravity.MaterialGramConnection
