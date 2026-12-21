import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! At least three signs through four ordered probes, using the actual
kind of improper cutoff data. No global absolute moment, no claim of
every later probe being pointwise negative. -/
namespace SAQG.Full.Dynamics.MovingShearUVCutoffSign
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 660000

def cumulative (g : ℝ → ℝ) (R : ℝ) : ℝ := ∫ s in Iic R, s*g s

theorem eventual_positive_cutoffs_to_zero_force_late_negative_probes
    (g : ℝ → ℝ) (hI : ∀ R : ℝ, IntegrableOn (fun s=>s*g s) (Iic R))
    (H : Tendsto (cumulative g) atTop (𝓝 0))
    (P : ∀ᶠ R in atTop, 0<cumulative g R) :
    ∀ T : ℝ, ∃ s>T, g s<0 := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 P
  intro T
  by_contra! hc
  let R := max (T+1) (max D 1)
  have R0 : 0<R := lt_of_lt_of_le zero_lt_one
    ((le_max_right D (1:ℝ)).trans (le_max_right (T+1) (max D 1)))
  have RT : T<R := lt_of_lt_of_le (by linarith) (le_max_left (T+1) (max D 1))
  have RP : 0<cumulative g R := hD R ((le_max_left D (1:ℝ)).trans
    (le_max_right (T+1) (max D 1)))
  have M : ∀ᶠ U in atTop, cumulative g R≤cumulative g U := by
    filter_upwards [eventually_ge_atTop R] with U hU
    have E := intervalIntegral.integral_Iic_sub_Iic (hI R) (hI U)
    rw [intervalIntegral.integral_of_le hU] at E
    have S : 0≤∫ s in Ioc R U, s*g s := by
      apply setIntegral_nonneg measurableSet_Ioc
      intro s hs
      exact mul_nonneg (R0.trans hs.1).le (hc s (RT.trans hs.1))
    unfold cumulative
    linarith
  exact (not_le_of_gt RP) (ge_of_tendsto H M)

theorem two_true_cutoff_moments_force_three_probe_sign_changes
    (g : ℝ → ℝ) (l r : ℝ) (hlr : l<r)
    (hI : Integrable g)
    (hLocal : ∀ R : ℝ, IntegrableOn (fun s=>s*g s) (Iic R))
    (h0 : (∫ s, g s)=0)
    (h1 : Tendsto (cumulative g) atTop (𝓝 0))
    (hEarly : ∀ s≤r, 0≤g s)
    (hOpen : ∀ s∈Ioo l r, 0<g s)
    (hCut : ∀ᶠ R in atTop, 0<cumulative g R) :
    ∃ a b c d : ℝ, a<b ∧ b<c ∧ c<d ∧ 0<g a ∧ g b<0 ∧ 0<g c ∧ g d<0 := by
  have Neg := eventual_positive_cutoffs_to_zero_force_late_negative_probes g hLocal h1 hCut
  let u := (l+r)/2
  have hu : u∈Ioo l r := ⟨by unfold u; linarith,by unfold u; linarith⟩
  let P := {s : ℝ | 0<g s}
  have hNE : P.Nonempty := ⟨u,hOpen u hu⟩
  have hCross : ∃ b c : ℝ, b<c ∧ g b<0 ∧ 0<g c := by
    by_contra! hn
    obtain ⟨b,_,hb⟩ := Neg r
    have hB : BddAbove P := ⟨b,fun s hs => le_of_not_gt (fun ht =>
      (not_lt_of_ge (hn b s ht hb)) hs)⟩
    let C := sSup P
    have hU : u≤C := le_csSup hB (hOpen u hu)
    let L := fun s : ℝ => (C-s)*g s
    have hL0 (s : ℝ) : 0≤L s := by
      rcases lt_trichotomy s C with h|h|h
      · obtain ⟨c,hc,hsc⟩ := exists_lt_of_lt_csSup hNE h
        have hs : 0≤g s := by
          by_contra! hnS
          exact (not_lt_of_ge (hn s c hsc hnS)) hc
        exact mul_nonneg (sub_nonneg.mpr h.le) hs
      · simp [L,h]
      · have hs : g s≤0 := le_of_not_gt (fun hp => (not_lt_of_ge (le_csSup hB hp)) h)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) hs
    have hFun : L=(fun s : ℝ => C*g s-s*g s) := by funext s; unfold L; ring
    have LI (R : ℝ) : IntegrableOn L (Iic R) := by
      rw [hFun]
      exact (hI.const_mul C).integrableOn.sub (hLocal R)
    have Limit : Tendsto (fun R : ℝ => ∫ s in Iic R, L s) atTop (𝓝 0) := by
      have K : Tendsto (fun R : ℝ => ∫ s in Iic R, g s) atTop (𝓝 0) := by
        rw [← h0]
        exact (aecover_Iic (μ:=volume) (tendsto_id : Tendsto (fun R : ℝ=>R) atTop atTop)).integral_tendsto_of_countably_generated hI
      have W := (K.const_mul C).sub h1
      simp only [mul_zero,sub_zero] at W
      apply W.congr'
      refine Eventually.of_forall (fun R => ?_)
      change C*(∫ s in Iic R,g s)-cumulative g R=∫ s in Iic R,L s
      rw [hFun,integral_sub (hI.const_mul C).integrableOn (hLocal R),integral_const_mul,
        cumulative]
    have Sub : Ioo l u⊆Iic u := fun _ h => h.2.le
    have LIo := (LI u).mono_set Sub
    have Strict : 0<∫ s in Ioo l u,L s := by
      apply (integral_pos_iff_support_of_nonneg hL0 LIo).2
      have ES : Ioo l u⊆Function.support L ∩ Ioo l u := by
        intro s hs
        refine ⟨?_,hs⟩
        exact (mul_pos (sub_pos.mpr (hs.2.trans_le hU))
          (hOpen s ⟨hs.1,hs.2.trans hu.2⟩)).ne'
      rw [Measure.restrict_apply₀']
      · calc
          0<volume (Ioo l u) := by
            rw [Real.volume_Ioo,ENNReal.ofReal_pos]
            exact sub_pos.mpr hu.1
          _≤volume (Function.support L ∩ Ioo l u) := measure_mono ES
      · exact measurableSet_Ioo.nullMeasurableSet
    have LM : ∀ᶠ R in atTop, (∫ s in Ioo l u,L s)≤∫ s in Iic R,L s := by
      filter_upwards [eventually_ge_atTop u] with R hR
      exact setIntegral_mono_set (LI R) (ae_of_all _ hL0)
        (Eventually.of_forall fun s hs => (Sub hs).trans hR)
    exact (not_le_of_gt Strict) (ge_of_tendsto Limit LM)
  obtain ⟨b,c,hbc,hb,hc⟩ := hCross
  have hbr : r<b := lt_of_not_ge (fun h => (not_lt_of_ge (hEarly b h)) hb)
  obtain ⟨d,hd,hnd⟩ := Neg c
  exact ⟨u,b,c,d,hu.2.trans hbr,hbc,hd,hOpen u hu,hb,hc,hnd⟩

#print axioms eventual_positive_cutoffs_to_zero_force_late_negative_probes
#print axioms two_true_cutoff_moments_force_three_probe_sign_changes
end
end SAQG.Full.Dynamics.MovingShearUVCutoffSign
