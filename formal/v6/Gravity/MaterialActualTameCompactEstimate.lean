import Gravity.MaterialActualTameScalarCore

/-! Finite C^k on a compact sub-tube of the common open domain.  The
constant is genuine coefficient data (finite Leibniz polynomial) and
does not depend on the perturbation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection.MaterialLinearExpression

variable {H I : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem jetNorm_continuousOn (f : H→ℝ) {U : Set H}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    ContinuousOn (fun x=>‖iteratedFDeriv ℝ k f x‖) U := by
  have s := (hf.continuousOn_iteratedFDerivWithin (m:=k) (by simp) hU.uniqueDiffOn).norm
  exact s.congr (fun x hx=>congrArg norm (iteratedFDerivWithin_of_isOpen k hU hx).symm)

omit [NormedSpace ℝ H] in
private theorem tame_cont_finset_sum {α : Type*} [DecidableEq α]
    (s : Finset α) {f : α→H→ℝ} {U : Set H}
    (h : ∀ i∈s,ContinuousOn (f i) U) :
    ContinuousOn (fun x=>∑ i∈s,f i x) U := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuousOn_const :
      ContinuousOn (fun _ : H=>(0:ℝ)) U)
  | insert i s hi hInd =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (hInd fun j hj=>h j (Finset.mem_insert_of_mem hj))

theorem continuous_weight (A : MaterialLinearExpression H I) {U : Set H}
    (hU : IsOpen U) (hA : SmoothCoefficients U A) (k : ℕ) :
    ContinuousOn (weight A k) U := by
  induction A generalizing k with
  | zero => exact continuousOn_const
  | slot i => exact continuousOn_const
  | add A B ha hb => exact (ha hA.1 k).add (hb hA.2 k)
  | scale a A ha =>
    change ContinuousOn (fun x=>∑ i∈Finset.range (k+1),
      (k.choose i:ℝ)*‖iteratedFDeriv ℝ i a x‖*weight A (k-i) x) U
    exact tame_cont_finset_sum _ (fun i _=>
      (continuousOn_const.mul (jetNorm_continuousOn a hU hA.1 i)).mul (ha hA.2 (k-i)))
  | diff d A ha => exact continuousOn_const.mul (ha hA (k+1))

/-- One finite coefficient constant controls all derivatives through k
on a compact subdomain of the same open smooth-coefficient tube. -/
theorem finite_compact_Ck_bound (A : MaterialLinearExpression H I)
    {U K : Set H} (hU : IsOpen U) (hK : IsCompact K) (sub : K⊆U)
    (hA : SmoothCoefficients U A) (k : ℕ) :
    ∃ L≥0,∀ h : I→H→ℝ,(∀ i,ContDiffOn ℝ ∞ (h i) U) →
      ∀ B≥0,(∀ x∈K,∀ i j,j≤k+order A → ‖iteratedFDeriv ℝ j (h i) x‖≤B) →
        ∀ x∈K,∀ j≤k,‖iteratedFDeriv ℝ j (eval h A) x‖≤L*B := by
  let W := fun q=>∑ j∈Finset.range (k+1),weight A j q
  have e : ContinuousOn W U :=
    tame_cont_finset_sum _ (fun j _=>continuous_weight A hU hA j)
  obtain ⟨L, hL⟩ := hK.bddAbove_image (e.mono sub)
  refine ⟨max L 0,le_max_right _ _,?_⟩
  intro h hh B b0 b x hx j hj
  have a := finite_jet_bound A h hU hA hh x (sub hx) j B b0
    (fun i r hr=>b x hx i r (hr.trans (Nat.add_le_add_right hj _)))
  have p : weight A j x≤W x := by
    exact Finset.single_le_sum (f:=fun j=>weight A j x)
      (fun j _=>weight_nonneg A j x) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have w : W x≤L := hL (mem_image_of_mem W hx)
  exact a.trans (mul_le_mul_of_nonneg_right (p.trans (w.trans (le_max_left _ _))) b0)

theorem cutoff_finite_compact_Ck_bound
    (A : MaterialLinearExpression H I) (χ : H→ℝ)
    {U K : Set H} (hU : IsOpen U) (hK : IsCompact K) (sub : K⊆U)
    (hA : SmoothCoefficients U A) (hχ : ContDiffOn ℝ ∞ χ U) (k : ℕ) :
    ∃ L≥0,∀ h : I→H→ℝ,(∀ i,ContDiffOn ℝ ∞ (h i) U) →
      ∀ B≥0,(∀ x∈K,∀ i j,j≤k+order A → ‖iteratedFDeriv ℝ j (h i) x‖≤B) →
        ∀ x∈K,∀ j≤k,
          ‖iteratedFDeriv ℝ j (fun x=>χ x*eval h A x) x‖≤L*B :=
  finite_compact_Ck_bound (.scale χ A) hU hK sub ⟨hχ,hA⟩ k

#print axioms finite_compact_Ck_bound
#print axioms cutoff_finite_compact_Ck_bound
end SAQG.Sections.Gravity.MaterialGramConnection.MaterialLinearExpression
