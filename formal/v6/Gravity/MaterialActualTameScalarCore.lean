import Gravity.MaterialActualCurlDifferential
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! A finite linear differential expression uses actual scalar Fréchet
partials. Its C^k estimate counts only derivatives of the perturbation;
the coefficient factors remain explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialSecondJets

variable {H I : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

inductive MaterialLinearExpression (H I : Type*) where
  | zero
  | slot (i : I)
  | add (A B : MaterialLinearExpression H I)
  | scale (a : H→ℝ) (A : MaterialLinearExpression H I)
  | diff (d : H) (A : MaterialLinearExpression H I)

namespace MaterialLinearExpression

def eval (h : I→H→ℝ) : MaterialLinearExpression H I→H→ℝ
  | .zero => fun _=>0
  | .slot i => h i
  | .add A B => fun x=>eval h A x+eval h B x
  | .scale a A => fun x=>a x*eval h A x
  | .diff d A => scalarPartial (eval h A) d

def order : MaterialLinearExpression H I→ℕ
  | .zero => 0
  | .slot _ => 0
  | .add A B => max (order A) (order B)
  | .scale _ A => order A
  | .diff _ A => order A+1

def SmoothCoefficients (U : Set H) : MaterialLinearExpression H I→Prop
  | .zero => True
  | .slot _ => True
  | .add A B => SmoothCoefficients U A ∧ SmoothCoefficients U B
  | .scale a A => ContDiffOn ℝ ∞ a U ∧ SmoothCoefficients U A
  | .diff _ A => SmoothCoefficients U A

def weight : MaterialLinearExpression H I→ℕ→H→ℝ
  | .zero,_,_ => 0
  | .slot _,_,_ => 1
  | .add A B,k,x => weight A k x+weight B k x
  | .scale a A,k,x => ∑ i∈Finset.range (k+1),
      (k.choose i:ℝ)*‖iteratedFDeriv ℝ i a x‖*weight A (k-i) x
  | .diff d A,k,x => ‖d‖*weight A (k+1) x

def finSum : (n : ℕ)→(Fin n→MaterialLinearExpression H I)→MaterialLinearExpression H I
  | 0,_ => .zero
  | n+1,f => .add (f 0) (finSum n (f ∘ Fin.succ))

theorem eval_finSum (h : I→H→ℝ) (n : ℕ) (f : Fin n→MaterialLinearExpression H I) (q : H) :
    eval h (finSum n f) q=∑ i,eval h (f i) q := by
  induction n with
  | zero => simp [finSum,eval]
  | succ n ih =>
    change eval h (f 0) q + eval h (finSum n (f ∘ Fin.succ)) q = _
    rw [ih,Fin.sum_univ_succ]
    rfl

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
theorem order_finSum_le (n : ℕ) (f : Fin n→MaterialLinearExpression H I)
    (b : ℕ) (h : ∀ i,order (f i)≤b) : order (finSum n f)≤b := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    exact max_le (h 0) (ih (f ∘ Fin.succ) (fun i=>h i.succ))

theorem smoothCoefficients_finSum (U : Set H) (n : ℕ) (f : Fin n→MaterialLinearExpression H I)
    (h : ∀ i,SmoothCoefficients U (f i)) : SmoothCoefficients U (finSum n f) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨h 0,ih (f ∘ Fin.succ) (fun i=>h i.succ)⟩

theorem weight_nonneg (A : MaterialLinearExpression H I) (k : ℕ) (q : H) :
    0≤weight A k q := by
  induction A generalizing k with
  | zero => exact le_rfl
  | slot i => exact zero_le_one
  | add A B ha hb => exact add_nonneg (ha k) (hb k)
  | scale a A ha =>
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (ha _))
  | diff d A ha => exact mul_nonneg (norm_nonneg _) (ha _)

theorem eval_smooth (A : MaterialLinearExpression H I) (h : I→H→ℝ)
    {U : Set H} (hU : IsOpen U) (hA : SmoothCoefficients U A)
    (hh : ∀ i,ContDiffOn ℝ ∞ (h i) U) : ContDiffOn ℝ ∞ (eval h A) U := by
  induction A with
  | zero => exact contDiffOn_const
  | slot i => exact hh i
  | add A B ha hb => exact (ha hA.1).add (hb hA.2)
  | scale a A ha => exact hA.1.mul (ha hA.2)
  | diff d A ha =>
    have s : ContDiffOn ℝ ∞ (fderiv ℝ (eval h A)) U :=
      (ha hA).fderiv_of_isOpen hU (by simp)
    exact s.clm_apply contDiffOn_const

private theorem fd_mul_bound_open
    {f g : H→ℝ} {U : Set H} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {q : H} (hq : q∈U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun x=>f x*g x) q‖ ≤ ∑ j∈Finset.range (k+1),
      (k.choose j:ℝ)*‖iteratedFDeriv ℝ j f q‖*‖iteratedFDeriv ℝ (k-j) g q‖ := by
  have e (r : ℕ) (u : H→ℝ) :
      iteratedFDerivWithin ℝ r u U q=iteratedFDeriv ℝ r u q :=
      iteratedFDerivWithin_of_isOpen r hU hq
  have b := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hq (n:=k) (by simp)
  simpa only [e] using b

/-- A pointwise member of the genuine C^k estimate. The exact
coefficient constant is a finite Leibniz polynomial; the data only
enter through derivatives of order at most k+order. -/
theorem finite_jet_bound (A : MaterialLinearExpression H I) (h : I→H→ℝ)
    {U : Set H} (hU : IsOpen U) (hA : SmoothCoefficients U A)
    (hh : ∀ i,ContDiffOn ℝ ∞ (h i) U) (q : H) (hq : q∈U) (k : ℕ) (B : ℝ) (_hB : 0≤B)
    (bounds : ∀ i j,j≤k+order A → ‖iteratedFDeriv ℝ j (h i) q‖≤B) :
    ‖iteratedFDeriv ℝ k (eval h A) q‖≤weight A k q*B := by
  induction A generalizing k with
  | zero =>
    by_cases e : k=0
    · subst k; simp [eval,weight]
    · simp [eval,weight,iteratedFDeriv_const_of_ne e]
  | slot i => simpa [eval,weight] using bounds i k (by rfl)
  | add A E ha he =>
    have sa := A.eval_smooth h hU hA.1 hh
    have se := E.eval_smooth h hU hA.2 hh
    have ha' := ha hA.1 k (fun i j hj=>bounds i j (hj.trans (Nat.add_le_add_left (le_max_left _ _) _)))
    have he' := he hA.2 k (fun i j hj=>bounds i j (hj.trans (Nat.add_le_add_left (le_max_right _ _) _)))
    change ‖iteratedFDeriv ℝ k (fun x=>eval h A x+eval h E x) q‖≤_
    rw [fun_iteratedFDeriv_add_apply ((sa.contDiffAt (hU.mem_nhds hq)).of_le (by simp))
      ((se.contDiffAt (hU.mem_nhds hq)).of_le (by simp))]
    exact (norm_add_le _ _).trans ((add_le_add ha' he').trans_eq (by simp [weight,add_mul]))
  | scale a A ha =>
    have sa := A.eval_smooth h hU hA.2 hh
    change ‖iteratedFDeriv ℝ k (fun x=>a x*eval h A x) q‖≤_
    apply (fd_mul_bound_open hU hA.1 sa hq k).trans
    rw [weight,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have b := ha hA.2 (k-i) (fun l j hj=>bounds l j
      (hj.trans (Nat.add_le_add_right (Nat.sub_le k i) _)))
    have s : 0≤(k.choose i:ℝ)*‖iteratedFDeriv ℝ i a q‖ :=
      mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left b s
  | diff d A ha =>
    have sa := A.eval_smooth h hU hA hh
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ (eval h A)) q :=
      (sa.contDiffAt (hU.mem_nhds hq)).fderiv_right (by simp)
    have b := ha hA (k+1) (fun i j hj=>bounds i j (hj.trans (by simp only [order]; omega)))
    change ‖iteratedFDeriv ℝ k (fun x=>fderiv ℝ (eval h A) x d) q‖≤_
    apply (norm_iteratedFDeriv_clm_apply_const hd (by simp)).trans
    rw [norm_iteratedFDeriv_fderiv]
    simpa only [weight,mul_assoc] using mul_le_mul_of_nonneg_left b (norm_nonneg d)

#print axioms finite_jet_bound
end MaterialLinearExpression
end SAQG.Sections.Gravity.MaterialGramConnection
