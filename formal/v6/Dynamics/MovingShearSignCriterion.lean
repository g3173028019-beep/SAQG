import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! §30 opening sentence: precise two-moment criterion for three
absorption sign alternations. The signed function here is normalized
by the squared probe energy. The two moment equalities and the final
negative band must be verified on the actual measured spectrum before
this conditional criterion can close the manuscript claim. -/
namespace SAQG.Full.Dynamics.MovingShearSignCriterion
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 600000

theorem two_vanishing_moments_force_three_sign_changes (g : ℝ → ℝ) (l r T : ℝ)
    (hlr : l<r) (hI : Integrable g) (hSI : Integrable (fun s : ℝ => s*g s))
    (h0 : (∫ s, g s)=0) (h1 : (∫ s, s*g s)=0)
    (hEarly : ∀ s≤r, 0≤g s) (hOpen : ∀ s∈Ioo l r, 0<g s)
    (hTail : ∀ s>T, g s<0) :
    ∃ a b c d : ℝ, a<b ∧ b<c ∧ c<d ∧ 0<g a ∧ g b<0 ∧ 0<g c ∧ g d<0 := by
  let u := (l+r)/2
  have hu : u∈Ioo l r := ⟨by unfold u; linarith,by unfold u; linarith⟩
  let P := {s : ℝ | 0<g s}
  have hNE : P.Nonempty := ⟨u,hOpen u hu⟩
  have hB : BddAbove P := ⟨T,fun s hs => le_of_not_gt (fun ht =>
    not_lt_of_ge (show 0≤g s from (show 0<g s from hs).le) (hTail s ht))⟩
  have hCross : ∃ b c : ℝ, b<c ∧ g b<0 ∧ 0<g c := by
    by_contra! hn
    let C := sSup P
    have hU : u≤C := le_csSup hB (hOpen u hu)
    let L := fun s : ℝ => (C-s)*g s
    have hL0 (s : ℝ) : 0≤L s := by
      rcases lt_trichotomy s C with h|h|h
      · obtain ⟨c,hc,hsc⟩ := exists_lt_of_lt_csSup hNE h
        have hs : 0≤g s := by
          by_contra! hnS
          exact (not_lt_of_ge (hn s c hsc hnS)) (show 0<g c from hc)
        exact mul_nonneg (sub_nonneg.mpr h.le) hs
      · simp [L,h]
      · have hs : g s≤0 := le_of_not_gt (fun hp => (not_lt_of_ge (le_csSup hB hp)) h)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) hs
    have hL (s : ℝ) : L s=C*g s-s*g s := by unfold L; ring
    have hFun : L=(fun s : ℝ => C*g s-s*g s) := funext hL
    have hLI : Integrable L := by
      rw [hFun]
      exact (hI.const_mul C).sub hSI
    have hNZ : 0 < volume (Function.support L) := by
      have hsub : Ioo l u ⊆ Function.support L := by
        intro s hs
        exact (mul_pos (sub_pos.mpr (hs.2.trans_le hU))
          (hOpen s ⟨hs.1,hs.2.trans hu.2⟩)).ne'
      have hμ : 0<volume (Ioo l u) := by
        rw [Real.volume_Ioo,ENNReal.ofReal_pos]
        exact sub_pos.mpr hu.1
      exact hμ.trans_le (measure_mono hsub)
    have hp := (integral_pos_iff_support_of_nonneg hL0 hLI).2 hNZ
    have he : (∫ s, L s)=0 := by
      rw [hFun,integral_sub (hI.const_mul _) hSI,integral_const_mul,h0,h1,mul_zero,sub_zero]
    exact hp.ne' he
  obtain ⟨b,c,hbc,hb,hc⟩ := hCross
  have hbr : r<b := lt_of_not_ge (fun h => (not_lt_of_ge (hEarly b h)) hb)
  let d := max T c+1
  have hd : c<d := by unfold d; linarith [le_max_right T c]
  have hdt : T<d := by unfold d; linarith [le_max_left T c]
  exact ⟨u,b,c,d,hu.2.trans hbr,hbc,hd,hOpen u hu,hb,hc,hTail d hdt⟩

#print axioms two_vanishing_moments_force_three_sign_changes
end
end SAQG.Full.Dynamics.MovingShearSignCriterion
