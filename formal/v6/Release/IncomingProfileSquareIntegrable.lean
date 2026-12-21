import Release.ProfileThreshold
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Square-integrability of the actual-profile shape from its rigorous
logarithmic response asymptotics. This keeps the two-channel norm B₀
finite without presuming a finite first moment of the clamped law. -/
namespace SAQG.Release.IncomingProfileSquareIntegrable
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 900000

theorem profile_sq_integrable_of_log (F L : ℝ) (K H : ℝ→ℝ)
    (hF : 0<F) (hH : Continuous H)
    (hK : Tendsto (fun s => K s/Real.log s) atTop (𝓝 L))
    (hEq : ∀ s>0, F*s*H s=K s) :
    IntegrableOn (fun s => H s^2) (Ici 0) := by
  let C := ‖L‖+1
  have hC : 0<C := by dsimp [C]; positivity
  have hK' : ∀ᶠ s in atTop, ‖K s/Real.log s‖<C :=
    (continuous_norm.continuousAt.tendsto.comp hK).eventually
      (Iio_mem_nhds (by dsimp [C]; linarith))
  have hlog := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).bound
    (show (0:ℝ)<1 by norm_num)
  have hB : ∀ᶠ s : ℝ in atTop, ‖H s‖ ≤ (C/F)*s ^ (-(3:ℝ)/4) := by
    filter_upwards [eventually_gt_atTop (1:ℝ),hK',hlog] with s hs hk hl
    have hs0 : 0<s := zero_lt_one.trans hs
    have hls : 0<Real.log s := Real.log_pos hs
    have hp : 0≤s ^ ((1:ℝ)/4) := Real.rpow_nonneg hs0.le _
    have hl' : Real.log s≤s ^ ((1:ℝ)/4) := by
      simpa only [one_mul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hls.le] using hl
    have hk' : ‖K s‖≤C*Real.log s := by
      rw [norm_div,Real.norm_of_nonneg hls.le] at hk
      exact (div_le_iff₀ hls).1 hk.le
    have hHK : ‖H s‖=‖K s‖/(F*s) := by
      rw [←hEq s hs0,norm_mul,Real.norm_of_nonneg (mul_nonneg hF.le hs0.le),
        mul_div_cancel_left₀ _ (mul_ne_zero hF.ne' hs0.ne')]
    rw [hHK]
    calc
      ‖K s‖/(F*s) ≤ (C*s ^ ((1:ℝ)/4))/(F*s) :=
        div_le_div_of_nonneg_right (hk'.trans (mul_le_mul_of_nonneg_left hl' hC.le))
          (mul_nonneg hF.le hs0.le)
      _ = (C/F)*s ^ (-(3:ℝ)/4) := by
        rw [show (-(3:ℝ)/4)=1/4-1 by norm_num,Real.rpow_sub_one hs0.ne']
        ring
  obtain ⟨b,hb⟩ := eventually_atTop.1 hB
  let A := max b 1
  have hA : 0<A := zero_lt_one.trans_le (le_max_right _ _)
  have hIcc : IntegrableOn (fun s => H s^2) (Icc (0:ℝ) A) :=
    (hH.pow 2).continuousOn.integrableOn_Icc
  have hTail₀ : IntegrableOn (fun s : ℝ => s ^ (-(3:ℝ)/2)) (Ioi A) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hA
  have hTail : IntegrableOn (fun s => H s^2) (Ioi A) := by
    apply (hTail₀.const_mul ((C/F)^2)).mono' (hH.pow 2).aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards with s hs
    have hs0 : 0<s := hA.trans hs
    have hu := hb s ((le_max_left b 1).trans hs.le)
    change ‖H s ^ 2‖ ≤ (C/F)^2 * s ^ (-(3:ℝ)/2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      H s^2 = ‖H s‖^2 := by rw [Real.norm_eq_abs,sq_abs]
      _ ≤ ((C/F)*s ^ (-(3:ℝ)/4))^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu _
      _ = (C/F)^2*(s ^ (-(3:ℝ)/2)) := by
        rw [mul_pow,pow_two (s ^ (-(3:ℝ)/4)),←Real.rpow_add hs0]
        norm_num
  have hCover : Icc (0:ℝ) A ∪ Ioi A=Ici 0 := by
    ext s
    constructor
    · rintro (hs|hs)
      · exact hs.1
      · exact hA.le.trans hs.le
    · intro hs
      rcases le_or_gt s A with hp|hp
      · exact Or.inl ⟨hs,hp⟩
      · exact Or.inr hp
  rw [←hCover]
  exact hIcc.union hTail

#print axioms profile_sq_integrable_of_log
end
end SAQG.Release.IncomingProfileSquareIntegrable
