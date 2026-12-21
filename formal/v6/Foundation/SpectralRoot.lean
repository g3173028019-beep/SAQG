import Foundation.GapAnalysis
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unique positive Gaussian contact root

For the continuum kernel in § "A force holding two embeddings together"
(the actual sech integral), every positive contact strength J has a
unique positive scalar spectral root at any nonnegative finite slip.
This is the spectral *equation*. Translating the root into an eigenvalue
on the manufactured contact Hamiltonian still requires the precise
rank-one operator/resolvent identification.
-/

set_option autoImplicit false
namespace SAQG.Foundation.ContactAnalysis
open MeasureTheory Filter Set
open scoped Topology

theorem bindingKernel_continuousAt {lam b s w : ℝ}
    (hl : 0 < lam) (hb : 0 < b) (hs : 0 ≤ s) :
    ContinuousAt (fun x => bindingKernel lam x s w) b := by
  exact (overlap_deriv_gap hb hs).continuousAt.div
    ((continuous_const.mul continuous_id).continuousAt)
    (mul_pos hl hb).ne'

/-- A constructive two-sided bracket: with A the integral at b=1,
take min(1,A/(λ y)), max(1,A/(λ y)) for any target y>0. -/
theorem bindingKernel_surjects_positive {lam s w y : ℝ}
    (hl : 0 < lam) (hs : 0 ≤ s) (hy : 0 < y) :
    ∃ b > 0, bindingKernel lam b s w = y := by
  let A := overlapIntegral 1 s w
  let a := A / (lam*y)
  let lo : ℝ := min 1 a
  let hi : ℝ := max 1 a
  have hA : 0 < A := overlap_pos zero_lt_one hs
  have ha : 0 < a := div_pos hA (mul_pos hl hy)
  have hlo : 0 < lo := lt_min zero_lt_one ha
  have hhi : 0 < hi := zero_lt_one.trans_le (le_max_left ..)
  have hl₁ : lo ≤ 1 := min_le_left ..
  have hh₁ : 1 ≤ hi := le_max_left ..
  have hb : lo ≤ hi := hl₁.trans hh₁
  have hla : lo ≤ a := min_le_right ..
  have hha : a ≤ hi := le_max_right ..
  have he : a*(lam*y)=A := div_mul_cancel₀ A (mul_pos hl hy).ne'
  have hlow : y ≤ bindingKernel lam lo s w := by
    apply (le_div_iff₀ (mul_pos hl hlo)).2
    have hi' : A ≤ overlapIntegral lo s w := by
      rcases hl₁.eq_or_lt with h | h
      · rw [h]
      · exact (overlap_strict_gap hlo h hs).le
    calc
      _ = lo*(lam*y) := by ring
      _ ≤ a*(lam*y) := mul_le_mul_of_nonneg_right hla (mul_pos hl hy).le
      _ = A := he
      _ ≤ _ := hi'
  have hhigh : bindingKernel lam hi s w ≤ y := by
    apply (div_le_iff₀ (mul_pos hl hhi)).2
    have hi' : overlapIntegral hi s w ≤ A := by
      rcases hh₁.eq_or_lt with h | h
      · rw [← h]
      · exact (overlap_strict_gap zero_lt_one h hs).le
    calc
      _ ≤ A := hi'
      _ = a*(lam*y) := he.symm
      _ ≤ hi*(lam*y) := mul_le_mul_of_nonneg_right hha (mul_pos hl hy).le
      _ = _ := by ring
  obtain ⟨b,hb',hy'⟩ := intermediate_value_Icc' (f := fun x => bindingKernel lam x s w) hb
    (fun x hx => (bindingKernel_continuousAt hl (hlo.trans_le hx.1) hs).continuousWithinAt)
    ⟨hhigh,hlow⟩
  exact ⟨b,hlo.trans_le hb'.1, hy'⟩

theorem physicalGapKernel_pos {lam d s w : ℝ}
    (hl : 0 < lam) (hd : 0 < d) (hs : 0 ≤ s) :
    0 < physicalGapKernel lam d s w := by
  have hb := Real.sqrt_pos.2 (div_pos hd hl)
  exact div_pos (overlap_pos hb hs) (mul_pos hl hb)

theorem physicalGapKernel_strictAnti {lam d e s w : ℝ}
    (hl : 0 < lam) (hd : 0 < d) (he : d < e) (hs : 0 ≤ s) :
    physicalGapKernel lam e s w < physicalGapKernel lam d s w :=
  bindingKernel_strict_gap hl (Real.sqrt_pos.2 (div_pos hd hl))
    (Real.sqrt_lt_sqrt (div_nonneg hd.le hl.le) (div_lt_div_of_pos_right he hl)) hs

theorem physicalGapKernel_surjects_positive {lam s w y : ℝ}
    (hl : 0 < lam) (hs : 0 ≤ s) (hy : 0 < y) :
    ∃ d > 0, physicalGapKernel lam d s w = y := by
  obtain ⟨b,hb,hy'⟩ := bindingKernel_surjects_positive (w := w) hl hs hy
  refine ⟨lam*b^2, mul_pos hl (pow_pos hb 2), ?_⟩
  unfold physicalGapKernel
  rw [mul_comm lam, mul_div_cancel_right₀ _ hl.ne', Real.sqrt_sq hb.le]
  exact hy'

theorem unique_positive_spectralRoot {lam J s w : ℝ}
    (hl : 0 < lam) (hJ : 0 < J) (hs : 0 ≤ s) :
    ∃! d : ℝ, 0 < d ∧ 1 = J * physicalGapKernel lam d s w := by
  obtain ⟨d,hd,hr⟩ := physicalGapKernel_surjects_positive (w := w) hl hs (inv_pos.2 hJ)
  have hroot : 1 = J * physicalGapKernel lam d s w := by rw [hr, mul_inv_cancel₀ hJ.ne']
  refine ⟨d,⟨hd,hroot⟩,?_⟩
  intro e he
  have heq : physicalGapKernel lam d s w = physicalGapKernel lam e s w :=
    mul_left_cancel₀ hJ.ne' (hroot.symm.trans he.2)
  rcases lt_trichotomy e d with h | h | h
  · exact False.elim (ne_of_lt (physicalGapKernel_strictAnti hl he.1 h hs) heq)
  · exact h
  · exact False.elim (ne_of_gt (physicalGapKernel_strictAnti hl hd h hs) heq)

/-- This is specifically the threshold in this continuum model. For
nonpositive J the kernel is positive so the scalar eigencondition
cannot hold; no positive threshold beyond J>0 appears. -/
theorem no_positive_root_nonpositive_J {lam J s w : ℝ}
    (hl : 0 < lam) (hJ : J ≤ 0) (hs : 0 ≤ s) :
    ¬ ∃ d : ℝ, 0 < d ∧ 1 = J * physicalGapKernel lam d s w := by
  rintro ⟨d,hd,h⟩
  have hn := mul_nonpos_of_nonpos_of_nonneg hJ (physicalGapKernel_pos hl hd hs (w := w)).le
  linarith

/-- One globally chosen positive root on J>0, extended by zero for
J≤0 only to use the ordinary derivative API. -/
noncomputable def spectralBranch (lam s w : ℝ) (hl : 0 < lam) (hs : 0 ≤ s) (J : ℝ) : ℝ :=
  if hJ : 0 < J then (unique_positive_spectralRoot (w := w) hl hJ hs).exists.choose else 0

theorem spectralBranch_spec {lam J s w : ℝ}
    (hl : 0 < lam) (hs : 0 ≤ s) (hJ : 0 < J) :
    0 < spectralBranch lam s w hl hs J ∧
    1 = J * physicalGapKernel lam (spectralBranch lam s w hl hs J) s w := by
  simpa only [spectralBranch, dite_eq_left hJ] using
    ((unique_positive_spectralRoot (w := w) hl hJ hs).exists.choose_spec)

theorem spectralBranch_strictMono {lam j J s w : ℝ}
    (hl : 0 < lam) (hs : 0 ≤ s) (hj : 0 < j) (h : j < J) :
    spectralBranch lam s w hl hs j < spectralBranch lam s w hl hs J := by
  let f := spectralBranch lam s w hl hs
  have hj' := spectralBranch_spec (w := w) hl hs hj
  have hJ' := spectralBranch_spec (w := w) hl hs (hj.trans h)
  change f j < f J
  by_contra! hle
  have hF : physicalGapKernel lam (f j) s w ≤ physicalGapKernel lam (f J) s w := by
    rcases hle.eq_or_lt with he | he
    · rw [he]
    · exact (physicalGapKernel_strictAnti hl hJ'.1 he hs).le
  have hp : 0 < physicalGapKernel lam (f j) s w := physicalGapKernel_pos hl hj'.1 hs
  have hbad := (mul_lt_mul_of_pos_right h hp).trans_le (mul_le_mul_of_nonneg_left hF (hj.trans h).le)
  exact (ne_of_lt hbad) (hj'.2.symm.trans hJ'.2)

theorem spectralBranch_continuousAt {lam J s w : ℝ}
    (hl : 0 < lam) (hs : 0 ≤ s) (hJ : 0 < J) :
    ContinuousAt (spectralBranch lam s w hl hs) J := by
  let f := spectralBranch lam s w hl hs
  let F := fun z => physicalGapKernel lam z s w
  have hspec := spectralBranch_spec (w := w) hl hs hJ
  have hp : ∀ᶠ j in 𝓝 J, 0 < j := Ioi_mem_nhds hJ
  apply tendsto_order.2
  constructor
  · intro x hx
    let lo := max x (f J / 2)
    have h0 : 0 < lo := (half_pos hspec.1).trans_le (le_max_right ..)
    have hlf : lo < f J := max_lt hx (half_lt_self hspec.1)
    have hlx : x ≤ lo := le_max_left ..
    have hV : 1 < J*F lo := hspec.2.trans_lt
      (mul_lt_mul_of_pos_left (physicalGapKernel_strictAnti hl h0 hlf hs) hJ)
    have hV' : ∀ᶠ j in 𝓝 J, 1 < j*F lo :=
      continuousAt_const.eventually_lt (continuous_id.mul_const _).continuousAt hV
    filter_upwards [hp,hV'] with j hj hjlo
    have hj' := spectralBranch_spec (w := w) hl hs hj
    change x < f j
    refine hlx.trans_lt ?_
    by_contra! hbad
    have hF : F lo ≤ F (f j) := by
      rcases hbad.eq_or_lt with he | he
      · rw [he]
      · exact (physicalGapKernel_strictAnti hl hj'.1 he hs).le
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hF hj.le).trans_eq hj'.2.symm)) hjlo
  · intro x hx
    have hV : J*F x < 1 := (mul_lt_mul_of_pos_left
      (physicalGapKernel_strictAnti hl hspec.1 hx hs) hJ).trans_eq hspec.2.symm
    have hV' : ∀ᶠ j in 𝓝 J, j*F x < 1 :=
      (continuous_id.mul_const _).continuousAt.eventually_lt continuousAt_const hV
    filter_upwards [hp,hV'] with j hj hjhi
    have hj' := spectralBranch_spec (w := w) hl hs hj
    change f j < x
    by_contra! hbad
    have hF : F (f j) ≤ F x := by
      rcases hbad.eq_or_lt with he | he
      · rw [he]
      · exact (physicalGapKernel_strictAnti hl (hspec.1.trans hx) he hs).le
    exact (not_lt_of_ge (hj'.2.trans_le (mul_le_mul_of_nonneg_left hF hj.le))) hjhi

theorem spectralBranch_hasDerivAt {lam J s w Fδ : ℝ}
    (hl : 0 < lam) (hs : 0 ≤ s) (hJ : 0 < J) (hδ : Fδ < 0)
    (hF : HasDerivAt (fun z => physicalGapKernel lam z s w) Fδ
      (spectralBranch lam s w hl hs J)) :
    HasDerivAt (spectralBranch lam s w hl hs) (1/(J^2*(-Fδ))) J := by
  let f := spectralBranch lam s w hl hs
  let F := fun z => physicalGapKernel lam z s w
  have hcomp : F ∘ f =ᶠ[𝓝 J] (fun j => j⁻¹) := by
    filter_upwards [Ioi_mem_nhds hJ] with j hj
    have hj' : 0 < j := hj
    apply mul_left_cancel₀ hj'.ne'
    rw [mul_inv_cancel₀ hj'.ne']
    exact (spectralBranch_spec (w := w) hl hs hj').2.symm
  have hd := HasDerivAt.of_comp_left (spectralBranch_continuousAt hl hs hJ)
    hF (hasDerivAt_inv hJ.ne') hδ.ne hcomp
  convert hd using 1
  ring

theorem spectralBranch_differentiable_with_positive_slope {lam J s w : ℝ}
    (hl : 0 < lam) (hs : 0 ≤ s) (hJ : 0 < J) :
    ∃ Fδ < 0, HasDerivAt (fun z => physicalGapKernel lam z s w) Fδ
      (spectralBranch lam s w hl hs J) ∧
      HasDerivAt (spectralBranch lam s w hl hs) (1/(J^2*(-Fδ))) J ∧
      0 < 1/(J^2*(-Fδ)) := by
  obtain ⟨Fδ,hδ,hF⟩ := binding_deriv_physical_gap_neg hl (spectralBranch_spec (w := w) hl hs hJ).1 hs
  exact ⟨Fδ,hδ,hF,spectralBranch_hasDerivAt hl hs hJ hδ hF,
    div_pos zero_lt_one (mul_pos (pow_pos hJ 2) (neg_pos.mpr hδ))⟩

end SAQG.Foundation.ContactAnalysis
