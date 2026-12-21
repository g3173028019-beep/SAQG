import Gravity.MaterialActualTameScalarCore

/-! The physical forcing AST is a finite sum of coefficient times
ordered forcing derivatives. Moving differentiation onto the coefficient
side is not optional: the two actual product-rule terms are retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter ContinuousLinearMap
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialSecondJets
open MaterialLinearExpression
variable {H I : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

structure NativeCorrectionTerm (H I : Type*) where
  coeff : H→ℝ
  slot : I
  word : List H

def nativeCorrectionOrderedDerivative (v : H→ℝ) : List H→H→ℝ
  | [] => v
  | d::w => scalarPartial (nativeCorrectionOrderedDerivative v w) d

def nativeCorrectionTermValue (h : I→H→ℝ) (t : NativeCorrectionTerm H I) (q : H) : ℝ :=
  t.coeff q*nativeCorrectionOrderedDerivative (h t.slot) t.word q

def nativeCorrectionTermSum (h : I→H→ℝ) (T : List (NativeCorrectionTerm H I)) (q : H) : ℝ :=
  (T.map (fun t=>nativeCorrectionTermValue h t q)).sum

def nativeCorrectionTermScale (a : H→ℝ) (t : NativeCorrectionTerm H I) : NativeCorrectionTerm H I :=
  ⟨fun x=>a x*t.coeff x,t.slot,t.word⟩

def nativeCorrectionTermDiff (d : H) (t : NativeCorrectionTerm H I) : List (NativeCorrectionTerm H I) :=
  [⟨scalarPartial t.coeff d,t.slot,t.word⟩,⟨t.coeff,t.slot,d::t.word⟩]

def actualCorrectionExpand : MaterialLinearExpression H I→List (NativeCorrectionTerm H I)
  | .zero => []
  | .slot i => [⟨fun _=>1,i,[]⟩]
  | .add A B => actualCorrectionExpand A ++ actualCorrectionExpand B
  | .scale a A => (actualCorrectionExpand A).map (nativeCorrectionTermScale a)
  | .diff d A => (actualCorrectionExpand A).flatMap (nativeCorrectionTermDiff d)

theorem original_correction_word_smooth {O : Set H} (hO : IsOpen O)
    (v : H→ℝ) (hv : ContDiffOn ℝ ∞ v O) (w : List H) :
    ContDiffOn ℝ ∞ (nativeCorrectionOrderedDerivative v w) O := by
  induction w with
  | nil => exact hv
  | cons d w ih =>
    exact (ih.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const

theorem original_correction_expanded_coefficients_smooth
    {O : Set H} (hO : IsOpen O) (A : MaterialLinearExpression H I)
    (hA : SmoothCoefficients O A) :
    ∀ t∈actualCorrectionExpand A,ContDiffOn ℝ ∞ t.coeff O := by
  induction A with
  | zero => simp [actualCorrectionExpand]
  | slot i => simpa [actualCorrectionExpand] using (contDiffOn_const (c:=(1:ℝ)) : ContDiffOn ℝ ∞ (fun _ : H=>(1:ℝ)) O)
  | add A B ha hb =>
    intro t ht
    rcases List.mem_append.mp ht with hl | hr
    · exact ha hA.1 t hl
    · exact hb hA.2 t hr
  | scale a A ha =>
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact hA.1.mul (ha hA.2 s hs)
  | diff d A ha =>
    intro t ht
    obtain ⟨u,hu,ht'⟩ := List.mem_flatMap.mp ht
    have U := ha hA u hu
    simp only [nativeCorrectionTermDiff,List.mem_cons,List.not_mem_nil,or_false] at ht'
    rcases ht' with rfl | rfl
    · exact (U.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
    · exact U

theorem original_correction_expanded_words_bounded
    (A : MaterialLinearExpression H I) :
    ∀ t∈actualCorrectionExpand A,t.word.length≤order A := by
  induction A with
  | zero => simp [actualCorrectionExpand]
  | slot i => simp [actualCorrectionExpand,order]
  | add A B ha hb =>
    intro t ht
    rcases List.mem_append.mp ht with hl | hr
    · exact (ha t hl).trans (le_max_left _ _)
    · exact (hb t hr).trans (le_max_right _ _)
  | scale a A ha =>
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact ha s hs
  | diff d A ha =>
    intro t ht
    obtain ⟨u,hu,ht'⟩ := List.mem_flatMap.mp ht
    simp only [nativeCorrectionTermDiff,List.mem_cons,List.not_mem_nil,or_false] at ht'
    rcases ht' with rfl | rfl
    · exact (ha u hu).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ha u hu)

private theorem nativeCorrectionTermSum_scale
    (h : I→H→ℝ) (T : List (NativeCorrectionTerm H I)) (a : H→ℝ) (q : H) :
    nativeCorrectionTermSum h (T.map (nativeCorrectionTermScale a)) q =
      a q*nativeCorrectionTermSum h T q := by
  induction T with
  | nil => simp [nativeCorrectionTermSum]
  | cons t T ih =>
    change (a q*t.coeff q)*nativeCorrectionOrderedDerivative (h t.slot) t.word q +
      nativeCorrectionTermSum h (T.map (nativeCorrectionTermScale a)) q =
      a q*(nativeCorrectionTermValue h t q+nativeCorrectionTermSum h T q)
    rw [ih,nativeCorrectionTermValue]
    ring

private theorem nativeCorrectionTermSum_smooth
    (h : I→H→ℝ) (T : List (NativeCorrectionTerm H I)) {O : Set H}
    (hO : IsOpen O) (hh : ∀ i,ContDiffOn ℝ ∞ (h i) O)
    (hA : ∀ t∈T,ContDiffOn ℝ ∞ t.coeff O) :
    ContDiffOn ℝ ∞ (nativeCorrectionTermSum h T) O := by
  induction T with
  | nil => exact contDiffOn_const
  | cons t T ih =>
    have S := (hA t (List.mem_cons_self ..)).mul
      (original_correction_word_smooth hO (h t.slot) (hh t.slot) t.word)
    exact S.add (ih (fun t ht=>hA t (List.mem_cons_of_mem _ ht)))

private theorem nativeCorrectionTermSum_diff
    (h : I→H→ℝ) (T : List (NativeCorrectionTerm H I)) (d : H) {O : Set H}
    (hO : IsOpen O) (hh : ∀ i,ContDiffOn ℝ ∞ (h i) O)
    (hA : ∀ t∈T,ContDiffOn ℝ ∞ t.coeff O) {q : H} (hq : q∈O) :
    nativeCorrectionTermSum h (T.flatMap (nativeCorrectionTermDiff d)) q =
      scalarPartial (nativeCorrectionTermSum h T) d q := by
  induction T with
  | nil =>
    change 0 = fderiv ℝ (fun _ : H=>(0:ℝ)) q d
    simp
  | cons t T ih =>
    have tc := (((hA t (List.mem_cons_self ..)) q hq).contDiffAt
      (hO.mem_nhds hq)).differentiableAt (by simp)
    have th := (((original_correction_word_smooth hO _ (hh t.slot) t.word) q hq).contDiffAt
      (hO.mem_nhds hq)).differentiableAt (by simp)
    have hT : ∀ u∈T,ContDiffOn ℝ ∞ u.coeff O := fun u hu=>hA u (List.mem_cons_of_mem _ hu)
    have Ts := (((nativeCorrectionTermSum_smooth h T hO hh hT) q hq).contDiffAt
      (hO.mem_nhds hq)).differentiableAt (by simp)
    have E := (tc.hasFDerivAt.fun_mul th.hasFDerivAt).fun_add Ts.hasFDerivAt
    change nativeCorrectionTermValue h ⟨scalarPartial t.coeff d,t.slot,t.word⟩ q+
       (nativeCorrectionTermValue h ⟨t.coeff,t.slot,d::t.word⟩ q+
        nativeCorrectionTermSum h (T.flatMap (nativeCorrectionTermDiff d)) q) =
      fderiv ℝ (fun x=>t.coeff x*nativeCorrectionOrderedDerivative (h t.slot) t.word x+
        nativeCorrectionTermSum h T x) q d
    rw [E.fderiv,ih hT]
    simp only [nativeCorrectionTermValue,nativeCorrectionOrderedDerivative,scalarPartial,
      add_apply,smul_apply,smul_eq_mul]
    ring

theorem original_correction_expansion_exact
    (h : I→H→ℝ) (A : MaterialLinearExpression H I) {O : Set H} (hO : IsOpen O)
    (hh : ∀ i,ContDiffOn ℝ ∞ (h i) O) (hA : SmoothCoefficients O A) :
    EqOn (eval h A) (nativeCorrectionTermSum h (actualCorrectionExpand A)) O := by
  induction A with
  | zero => exact fun _ _=>rfl
  | slot i => intro x _; simp [eval,actualCorrectionExpand,nativeCorrectionTermSum,
      nativeCorrectionTermValue,nativeCorrectionOrderedDerivative]
  | add A B ha hb =>
    intro x hx
    have E (C D : List (NativeCorrectionTerm H I)) :
        nativeCorrectionTermSum h (C++D) x=nativeCorrectionTermSum h C x+
          nativeCorrectionTermSum h D x := by simp [nativeCorrectionTermSum]
    exact (congrArg₂ (·+·) (ha hA.1 hx) (hb hA.2 hx)).trans (E _ _).symm
  | scale a A ha =>
    intro x hx
    exact (congrArg (fun u : ℝ=>a x*u) (ha hA.2 hx)).trans (nativeCorrectionTermSum_scale h _ a x).symm
  | diff d A ha =>
    intro x hx
    have E : eval h A =ᶠ[𝓝 x] nativeCorrectionTermSum h (actualCorrectionExpand A) := by
      filter_upwards [show ∀ᶠ y in 𝓝 x,y∈O from hO.mem_nhds hx] with y hy
      exact ha hA hy
    have D := nativeCorrectionTermSum_diff h (actualCorrectionExpand A) d hO hh
      (original_correction_expanded_coefficients_smooth hO A hA) hx
    exact (congrArg (fun L : H→L[ℝ]ℝ=>L d) E.fderiv_eq).trans D.symm

#print axioms original_correction_word_smooth
#print axioms original_correction_expanded_coefficients_smooth
#print axioms original_correction_expanded_words_bounded
#print axioms original_correction_expansion_exact
end SAQG.Sections.Gravity.MaterialGramConnection
