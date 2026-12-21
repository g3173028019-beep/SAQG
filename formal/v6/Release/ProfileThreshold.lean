import Mathlib.MeasureTheory.Measure.ResolventTransform
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Release.Reconstruction
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Part V, rev:profiles and the canonical release threshold. All integrals are
actual Lebesgue/Bochner integrals. The scalar pair cut opens only above the
mass threshold; the resulting test concerns the particular instantaneous
coordinate, not a causally produced on-shell pair form factor. -/
set_option maxHeartbeats 800000

namespace SAQG.Release.ProfileThreshold
open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def scalarWeight (b F : ℝ) (H : ℝ → ℝ) (s : ℝ) : ℝ :=
  (max (s-b) 0)^((5:ℝ)/2) * (H s^2/(1920*Real.pi^2*F*s^((5:ℝ)/2)))

def gravWeight (F : ℝ) (H : ℝ → ℝ) (s : ℝ) : ℝ :=
  (9/(960*Real.pi^2*F))*H s^2

def cutPrefactor (F : ℝ) (H : ℝ → ℝ) (s : ℝ) : ℝ :=
  H s^2/(1920*Real.pi^2*F*s^((5:ℝ)/2))

def belowQ (χ F : ℝ) (H : ℝ → ℝ) (s : ℝ) : ℝ :=
  1-χ*(∫ w in 0..s, gravWeight F H w)

def canonicalQ (χ b F : ℝ) (H : ℝ → ℝ) (s : ℝ) : ℝ :=
  1-χ*(∫ w in 0..s, gravWeight F H w + scalarWeight b F H w)

def releaseProfile (g χ b F : ℝ) (H : ℝ → ℝ) (s : ℝ) : ℝ :=
  g*H s/canonicalQ χ b F H s

private theorem scalarWeight_of_le (b F : ℝ) (H : ℝ → ℝ) {s : ℝ} (hs : s ≤ b) :
    scalarWeight b F H s = 0 := by
  simp [scalarWeight, max_eq_right (sub_nonpos.mpr hs), Real.zero_rpow (by norm_num : (5:ℝ)/2 ≠ 0)]

/-- The scalar weight is the actual two-body threshold of rev:profiles,
including its fixed 1920π²F normalization. -/
theorem scalarWeight_rev_profiles (b F : ℝ) (H : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    scalarWeight b F H s = (max (1-b/s) 0)^((5:ℝ)/2) * H s^2/(1920*Real.pi^2*F) := by
  by_cases hb : b < s
  · have hm : 0 ≤ 1-b/s := sub_nonneg.mpr ((div_lt_one hs).mpr hb).le
    rw [scalarWeight, max_eq_left (sub_nonneg.mpr hb.le), max_eq_left hm,
      show 1-b/s = (s-b)/s by field_simp [hs.ne'],
      Real.div_rpow (sub_nonneg.mpr hb.le) hs.le]
    ring
  · rw [scalarWeight_of_le b F H (not_lt.mp hb), max_eq_right
      (sub_nonpos.mpr ((le_div_iff₀ hs).mpr (by simpa using not_lt.mp hb)))]
    simp [Real.zero_rpow (by norm_num : (5:ℝ)/2 ≠ 0)]

private theorem cutPrefactor_cont (F : ℝ) (H : ℝ → ℝ) (hF : 0 < F)
    {x : ℝ} (hx : 0 < x) (hH : ContinuousAt H x) :
    ContinuousAt (cutPrefactor F H) x := by
  unfold cutPrefactor
  apply (hH.pow 2).div
  · exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (5:ℝ)/2)).continuousAt.const_mul _
  · positivity

private theorem scalarWeight_continuous (b F : ℝ) (H : ℝ → ℝ) (hb : 0 < b) (hF : 0 < F)
    (hH : Continuous H) : Continuous (scalarWeight b F H) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : 0 < x
  · exact ((Real.continuous_rpow_const (by norm_num : 0 ≤ (5:ℝ)/2)).comp
        ((continuous_id.sub continuous_const).max continuous_const)).continuousAt.mul
      (cutPrefactor_cont F H hF hx hH.continuousAt)
  · refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt (not_lt.mp hx) hb)] with t ht
    exact (scalarWeight_of_le b F H (mem_Iio.mp ht).le).symm

private theorem gravWeight_continuous (F : ℝ) (H : ℝ → ℝ) (hH : Continuous H) :
    Continuous (gravWeight F H) := (hH.pow 2).const_mul _

private theorem splitQ (χ b F : ℝ) (H : ℝ → ℝ) (hb : 0 < b) (hF : 0 < F)
    (hH : Continuous H) (s : ℝ) :
    canonicalQ χ b F H s - belowQ χ F H s =
      -χ*(∫ w in b..s, scalarWeight b F H w) := by
  have hS (x y : ℝ) : IntervalIntegrable (scalarWeight b F H) volume x y :=
    (scalarWeight_continuous b F H hb hF hH).intervalIntegrable x y
  have hG (x y : ℝ) : IntervalIntegrable (gravWeight F H) volume x y :=
    (gravWeight_continuous F H hH).intervalIntegrable x y
  have h₀ : (∫ w in (0:ℝ)..b, scalarWeight b F H w) = 0 := by
    calc
      (∫ w in (0:ℝ)..b, scalarWeight b F H w) = ∫ _ in (0:ℝ)..b, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro w hw
        rw [uIcc_of_le hb.le] at hw
        exact scalarWeight_of_le b F H hw.2
      _ = 0 := intervalIntegral.integral_zero
  have hs := intervalIntegral.integral_add_adjacent_intervals (hS 0 b) (hS b s)
  rw [h₀, zero_add] at hs
  unfold canonicalQ belowQ
  rw [intervalIntegral.integral_add (hG 0 s) (hS 0 s), ← hs]
  ring

/-- The scalar contribution vanishes identically on the low-energy side. -/
theorem below_threshold (χ b F : ℝ) (H : ℝ → ℝ) (hb : 0 < b) (hF : 0 < F)
    (hH : Continuous H) {s : ℝ} (hs : s ≤ b) :
    canonicalQ χ b F H s = belowQ χ F H s := by
  apply sub_eq_zero.mp
  rw [splitQ χ b F H hb hF hH]
  have he : (∫ w in b..s, scalarWeight b F H w) = 0 := by
    calc
      (∫ w in b..s, scalarWeight b F H w) = ∫ _ in b..s, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro w hw
        rw [uIcc_comm, uIcc_of_le hs] at hw
        exact scalarWeight_of_le b F H hw.2
      _ = 0 := intervalIntegral.integral_zero
  rw [he, mul_zero]

private theorem scaled_scalar (b F : ℝ) (H : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ w in b..b+δ, scalarWeight b F H w) / δ^((7:ℝ)/2) =
      ∫ u in (0:ℝ)..1, u^((5:ℝ)/2)*cutPrefactor F H (b+δ*u) := by
  have hs := intervalIntegral.integral_comp_add_right
    (a := (0:ℝ)) (b := δ) (scalarWeight b F H) b
  have hm := intervalIntegral.smul_integral_comp_mul_right
    (a := (0:ℝ)) (b := (1:ℝ)) (fun y => scalarWeight b F H (y+b)) δ
  simp only [zero_mul, one_mul, smul_eq_mul] at hm
  simp only [zero_add, add_comm δ b] at hs
  rw [← hs, ← hm]
  have he : (∫ x in (0:ℝ)..1, scalarWeight b F H (x*δ+b)) =
      ∫ x in (0:ℝ)..1, δ^((5:ℝ)/2) * (x^((5:ℝ)/2)*cutPrefactor F H (b+δ*x)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    dsimp only
    unfold scalarWeight cutPrefactor
    rw [show x*δ+b-b = x*δ by ring, max_eq_left (mul_nonneg hx.1 hδ.le),
      Real.mul_rpow hx.1 hδ.le, show x*δ+b = b+δ*x by ring]
    ring
  rw [he, intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm δ,
    ← Real.rpow_add_one hδ.ne']
  norm_num1
  have hden : 0 < δ^((7:ℝ)/2) := Real.rpow_pos_of_pos hδ _
  field_simp [hden.ne']

private theorem unitPowerIntegral :
    (∫ u in (0:ℝ)..1, u^((5:ℝ)/2)) = 2/7 := by
  rw [integral_rpow (Or.inl (by norm_num : -1 < (5:ℝ)/2))]
  norm_num [Real.zero_rpow (show (5:ℝ)/2+1 ≠ 0 by norm_num)]

private theorem weighted_unit_limit (f : ℝ → ℝ) (b : ℝ) (hm : Measurable f) (hf : ContinuousAt f b) :
    Tendsto (fun δ : ℝ => ∫ u in (0:ℝ)..1, u^((5:ℝ)/2)*f (b+δ*u))
      (𝓝[>] (0:ℝ)) (𝓝 ((2/7)*f b)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hFp : ∀ᶠ w in 𝓝 b, ‖f w‖ < ‖f b‖+1 :=
    hf.norm.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hFp
  have hT : Tendsto (fun δ : ℝ => ∫ u, u^((5:ℝ)/2)*f (b+δ*u) ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ u, u^((5:ℝ)/2)*f b ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f b‖+1)
      (.of_forall fun δ => ?_) ?_ (integrable_const _) ?_
    · apply Measurable.aestronglyMeasurable
      exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (5:ℝ)/2)).measurable.mul
        (hm.comp (by fun_prop))
    · have hu : ∀ᵐ u ∂μ, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
      have hδp : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), δ ∈ Ioi 0 := self_mem_nhdsWithin
      filter_upwards [hδp, nhdsWithin_le_nhds (Iio_mem_nhds hr)] with δ hδp hδr
      filter_upwards [hu] with u hu
      have hp : 0 < δ := hδp
      have hbr : b+δ*u ∈ Metric.ball b r := by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hp.le hu.1.le)]
        calc
          δ*u ≤ δ*1 := mul_le_mul_of_nonneg_left hu.2 hp.le
          _ < r := by simpa using hδr
      have hw : 0 ≤ u^((5:ℝ)/2) := Real.rpow_nonneg hu.1.le _
      have hw' : u^((5:ℝ)/2) ≤ 1 := Real.rpow_le_one hu.1.le hu.2 (by norm_num)
      rw [norm_mul, Real.norm_of_nonneg hw]
      calc
        _ ≤ 1 * ‖f (b+δ*u)‖ := mul_le_mul_of_nonneg_right hw' (norm_nonneg _)
        _ ≤ _ := by simpa only [one_mul] using (hball hbr).le
    · apply ae_of_all
      intro u
      refine tendsto_const_nhds.mul (hf.tendsto.comp ?_)
      have hc : ContinuousAt (fun δ : ℝ => b+δ*u) 0 := by fun_prop
      simpa only [zero_mul, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have he : (∫ u, u^((5:ℝ)/2)*f b ∂μ) = (2/7)*f b := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const, unitPowerIntegral]
  rw [he] at hT
  simpa only [intervalIntegral.integral_of_le zero_le_one, μ] using hT

/-- Exact leading 7/2 coefficient, with the sign and all manuscript constants.
Uses real variable substitution and dominated convergence of the smooth prefactor. -/
theorem canonicalQ_seven_halves (χ b F : ℝ) (H : ℝ → ℝ) (hb : 0 < b) (hF : 0 < F)
    (hH : Continuous H) :
    Tendsto (fun δ : ℝ => (canonicalQ χ b F H (b+δ) - belowQ χ F H (b+δ)) / δ^((7:ℝ)/2))
      (𝓝[>] (0:ℝ))
      (𝓝 (-(2*χ*H b^2)/(7*(1920*Real.pi^2)*F*b^((5:ℝ)/2)))) := by
  have hc := weighted_unit_limit (cutPrefactor F H) b (by
    unfold cutPrefactor
    fun_prop) (cutPrefactor_cont F H hF hb hH.continuousAt)
  have hd := hc.const_mul (-χ)
  have he : -χ*((2/7)*cutPrefactor F H b) =
      -(2*χ*H b^2)/(7*(1920*Real.pi^2)*F*b^((5:ℝ)/2)) := by
    unfold cutPrefactor
    ring
  rw [he] at hd
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with δ hδ
  rw [splitQ χ b F H hb hF hH, mul_div_assoc, scaled_scalar b F H (mem_Ioi.mp hδ)]


/-- Literal two-sided little-o law in the manuscript, combining the proven
right-hand coefficient with exact absence of the scalar channel on the left. -/
theorem canonicalQ_threshold_littleO (χ b F : ℝ) (H : ℝ → ℝ)
    (hb : 0 < b) (hF : 0 < F) (hH : Continuous H) :
    (fun δ : ℝ => canonicalQ χ b F H (b+δ) - belowQ χ F H (b+δ) +
      (2*χ*H b^2)/(7*(1920*Real.pi^2)*F*b^((5:ℝ)/2)) * (max δ 0)^((7:ℝ)/2))
      =o[𝓝 (0:ℝ)] (fun δ => |δ|^((7:ℝ)/2)) := by
  let C := (2*χ*H b^2)/(7*(1920*Real.pi^2)*F*b^((5:ℝ)/2))
  let N (δ : ℝ) := canonicalQ χ b F H (b+δ) - belowQ χ F H (b+δ) +
      C*(max δ 0)^((7:ℝ)/2)
  let D (δ : ℝ) := |δ|^((7:ℝ)/2)
  change N =o[𝓝 (0:ℝ)] D
  have hleft (δ : ℝ) (hδ : δ ≤ 0) : N δ = 0 := by
    have he := below_threshold χ b F H hb hF hH (s:=b+δ) (by linarith)
    simp [N, he, max_eq_right hδ, Real.zero_rpow (by norm_num : (7:ℝ)/2 ≠ 0)]
  apply (Asymptotics.isLittleO_iff_tendsto ?_).mpr
  · have hRight : Tendsto (fun δ => N δ/D δ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have ho := canonicalQ_seven_halves χ b F H hb hF hH
      have ho' : Tendsto (fun δ : ℝ => (canonicalQ χ b F H (b+δ)-belowQ χ F H (b+δ)) /
          δ^((7:ℝ)/2)) (𝓝[>] (0:ℝ)) (𝓝 (-C)) := by simpa [C, neg_div] using ho
      have hT := ho'.add (tendsto_const_nhds (x:=C))
      rw [neg_add_cancel] at hT
      apply hT.congr'
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s:=Ioi 0)] with δ hδ
      have hp : 0 < δ := hδ
      have hne := (Real.rpow_pos_of_pos hp ((7:ℝ)/2)).ne'
      simp [N, D, abs_of_pos hp, max_eq_left hp.le, add_div, hne]
    have hLeft : Tendsto (fun δ => N δ/D δ) (𝓝[≤] (0:ℝ)) (𝓝 0) := by
      refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s:=Iic 0)] with δ hδ
      simp [hleft δ hδ]
    have hS : 𝓝[>] (0:ℝ) ⊔ 𝓝[≤] (0:ℝ) = 𝓝 0 := by
      rw [← nhdsWithin_union, Ioi_union_Iic, nhdsWithin_univ]
    have hT : Tendsto (fun δ => N δ/D δ) (𝓝[>] (0:ℝ) ⊔ 𝓝[≤] (0:ℝ)) (𝓝 0) :=
      tendsto_sup.mpr ⟨hRight,hLeft⟩
    rwa [hS] at hT
  · intro δ h
    by_cases hδ : δ ≤ 0
    · exact hleft δ hδ
    · exact ((Real.rpow_pos_of_pos (abs_pos.mpr (lt_of_not_ge hδ).ne') ((7:ℝ)/2)).ne' h).elim

#print axioms canonicalQ_threshold_littleO

#print axioms scalarWeight_rev_profiles
#print axioms below_threshold
#print axioms canonicalQ_seven_halves

private theorem scalarWeight_not_analytic (b F : ℝ) (H : ℝ → ℝ)
    (hb : 0 < b) (hF : 0 < F) (hHb : H b ≠ 0) (hH : ContinuousAt H b) :
    ¬ AnalyticAt ℝ (scalarWeight b F H) b := by
  intro ha
  have hlmem : ∀ᶠ s : ℝ in 𝓝[<] b, s ∈ Iio b := self_mem_nhdsWithin
  have hlo : ∀ᶠ s : ℝ in 𝓝[<] b, scalarWeight b F H s = 0 :=
    hlmem.mono fun _ h => scalarWeight_of_le b F H (mem_Iio.mp h).le
  have hf : ∃ᶠ s in 𝓝[≠] b, scalarWeight b F H s = 0 :=
    hlo.frequently.filter_mono (nhdsWithin_mono b (fun _ hs => (mem_Iio.mp hs).ne))
  have he := (ha.frequently_zero_iff_eventually_zero).mp hf
  have hn : ∀ᶠ s : ℝ in 𝓝 b, H s ≠ 0 :=
    hH.eventually (isOpen_ne.mem_nhds hHb)
  have hright : ∀ᶠ s : ℝ in 𝓝[>] b, s ∈ Ioi b := self_mem_nhdsWithin
  have hnr : ∀ᶠ s : ℝ in 𝓝[>] b, H s ≠ 0 := hn.filter_mono nhdsWithin_le_nhds
  have her : ∀ᶠ s : ℝ in 𝓝[>] b, scalarWeight b F H s = 0 :=
    he.filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, hHs, hzero⟩ := (hright.and (hnr.and her)).exists
  have hs' : b < s := hs
  have hsp := hb.trans hs'
  have : 0 < scalarWeight b F H s := by
    rw [scalarWeight, max_eq_left (sub_nonneg.mpr hs'.le)]
    exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs') _)
      (div_pos (sq_pos_of_ne_zero hHs) (by positivity : 0 < 1920*Real.pi^2*F*s^((5:ℝ)/2)))
  exact this.ne' hzero

private theorem canonicalQ_deriv (χ b F : ℝ) (H : ℝ → ℝ)
    (hb : 0 < b) (hF : 0 < F) (hH : Continuous H) (s : ℝ) :
    HasDerivAt (canonicalQ χ b F H) (-χ*(gravWeight F H s+scalarWeight b F H s)) s := by
  let f := fun w => gravWeight F H w + scalarWeight b F H w
  have hc : Continuous f := (gravWeight_continuous F H hH).add
    (scalarWeight_continuous b F H hb hF hH)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  convert (hasDerivAt_const s (1:ℝ)).sub (hd.const_mul χ) using 1
  · rfl
  · dsimp only [f]
    ring

/-- The threshold cannot be canceled by the analytic graviton background.
If q were analytic, its actual FTC derivative would make the pure scalar
threshold analytic, contradicting the left/right opening. -/
theorem canonicalQ_not_analytic (χ b F : ℝ) (H : ℝ → ℝ)
    (hχ : χ ≠ 0) (hb : 0 < b) (hF : 0 < F) (hHb : H b ≠ 0)
    (hH : Continuous H) (han : AnalyticAt ℝ H b) :
    ¬ AnalyticAt ℝ (canonicalQ χ b F H) b := by
  intro hq
  have hg : AnalyticAt ℝ (gravWeight F H) b := analyticAt_const.mul (han.pow 2)
  have hA : AnalyticAt ℝ (fun s => (-χ)⁻¹*deriv (canonicalQ χ b F H) s-gravWeight F H s) b :=
    (analyticAt_const.mul hq.deriv).sub hg
  apply scalarWeight_not_analytic b F H hb hF hHb hH.continuousAt
  apply hA.congr
  filter_upwards with s
  rw [(canonicalQ_deriv χ b F H hb hF hH s).deriv]
  field_simp [hχ]
  ring

/-- The actual normalized profile g_g H/q is nonanalytic through the
scalar threshold, as long as its denominator and numerator there are nonzero. -/
theorem normalized_profile_not_analytic (g χ b F : ℝ) (H : ℝ → ℝ)
    (hg : g ≠ 0) (hχ : χ ≠ 0) (hb : 0 < b) (hF : 0 < F) (hHb : H b ≠ 0)
    (hH : Continuous H) (han : AnalyticAt ℝ H b) (hq : canonicalQ χ b F H b ≠ 0) :
    ¬ AnalyticAt ℝ (releaseProfile g χ b F H) b := by
  intro hp
  have hp₀ : releaseProfile g χ b F H b ≠ 0 := div_ne_zero (mul_ne_zero hg hHb) hq
  have hqa : AnalyticAt ℝ (fun s => g*H s / releaseProfile g χ b F H s) b :=
    (analyticAt_const.mul han).div hp hp₀
  apply canonicalQ_not_analytic χ b F H hχ hb hF hHb hH han
  apply hqa.congr
  have hQc := (canonicalQ_deriv χ b F H hb hF hH b).continuousAt
  filter_upwards [hH.continuousAt.eventually (isOpen_ne.mem_nhds hHb),
    hQc.eventually (isOpen_ne.mem_nhds hq)] with s hhs hqs
  rw [releaseProfile, div_div_eq_mul_div]
  field_simp [hg, hhs]

/-- The invariant s of the actual transverse momentum line has nonzero
derivative at the positive massive threshold. No threshold pathology comes
from changing coordinates between s and the transverse frequency. -/
theorem transverse_profile_not_analytic (g χ b F y k : ℝ) (H : ℝ → ℝ)
    (hy : 0 < y) (hy' : y < 1) (hk : 0 < k)
    (hs : k^2/(y*(1-y)) = b)
    (hg : g ≠ 0) (hχ : χ ≠ 0) (hb : 0 < b) (hF : 0 < F) (hHb : H b ≠ 0)
    (hH : Continuous H) (han : AnalyticAt ℝ H b) (hq : canonicalQ χ b F H b ≠ 0) :
    ¬ AnalyticAt ℝ (fun r => releaseProfile g χ b F H (r^2/(y*(1-y)))) k := by
  intro h
  let s : ℝ → ℝ := fun r => r^2/(y*(1-y))
  have hy0 : 0 < y*(1-y) := by positivity
  have hA : AnalyticAt ℝ s k := (analyticAt_id.pow 2).div analyticAt_const hy0.ne'
  have hd : HasDerivAt s (2*k/(y*(1-y))) k := by
    convert ((hasDerivAt_id k).pow 2).div_const (y*(1-y)) using 1
    · rfl
    · simp
  have h' : deriv s k ≠ 0 := by rw [hd.deriv]; positivity
  have hS : AnalyticAt ℝ (releaseProfile g χ b F H) (s k) :=
    (analyticAt_comp_iff_of_deriv_ne_zero hA h').mp h
  exact normalized_profile_not_analytic g χ b F H hg hχ hb hF hHb hH han hq (hs ▸ hS)

#print axioms canonicalQ_not_analytic
#print axioms normalized_profile_not_analytic
#print axioms transverse_profile_not_analytic

/-- The analytic formula of the actual clamped probability law, using the
same resolvent measure, rather than a freely chosen smooth response. -/
def clampedExtension (P : Measure ℝ) (z : ℂ) : ℂ :=
  1-z*resolventTransform P (-z)

/-- Only the physically spacelike axis is used. The max simply defines a
continuous extension by a constant outside that axis; no analytic continuation
through the negative-axis cut is asserted. -/
def spacelikeH (P : Measure ℝ) (s : ℝ) : ℝ :=
  (clampedExtension P ((max s 0:ℝ):ℂ)).re

private theorem clampedExtension_analytic (P : Measure ℝ) [IsProbabilityMeasure P]
    (a : ℝ) (hP : ∀ᵐ t ∂P, a ≤ t) (z : ℂ) (hz : -a < z.re) :
    AnalyticAt ℂ (clampedExtension P) z := by
  have hp := Measure.support_subset_of_isClosed isClosed_Ici hP
  have hnot : -z ∈ (algebraMap ℝ ℂ '' P.support)ᶜ := by
    change -z ∉ algebraMap ℝ ℂ '' P.support
    rintro ⟨t,ht,hte⟩
    have hr : t = -z.re := by simpa using congrArg Complex.re hte
    have ha : a ≤ t := hp ht
    linarith
  have hc : IsClosed (algebraMap ℝ ℂ '' P.support) :=
    (algebraMap_isometry ℝ ℂ).isClosedEmbedding.isClosedMap _ Measure.isClosed_support
  have hR := ((hc.isOpen_compl.analyticOn_iff_analyticOnNhd).1
    (analyticOn_resolventTransform (μ:=P))) (-z) hnot
  unfold clampedExtension
  exact analyticAt_const.sub (analyticAt_id.mul (hR.comp analyticAt_id.neg))

theorem actual_spacelikeH_analytic (P : Measure ℝ) [IsProbabilityMeasure P]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hP : ∀ᵐ t ∂P, a ≤ t) :
    AnalyticAt ℝ (spacelikeH P) b := by
  have hC := clampedExtension_analytic P a hP (b:ℂ) (by rw [Complex.ofReal_re]; linarith)
  have hR : AnalyticAt ℝ (fun s : ℝ => (clampedExtension P (s:ℂ)).re) b :=
    (Complex.reCLM.analyticAt _).comp ((hC.restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt b))
  refine hR.congr ?_
  filter_upwards [Ioi_mem_nhds hb] with s hs
  simp only [spacelikeH, max_eq_left (mem_Ioi.mp hs).le]

theorem actual_spacelikeH_continuous (P : Measure ℝ) [IsProbabilityMeasure P]
    (a : ℝ) (ha : 0 < a) (hP : ∀ᵐ t ∂P, a ≤ t) :
    Continuous (spacelikeH P) := by
  rw [continuous_iff_continuousAt]
  intro s
  have hz : -a < (((max s 0:ℝ):ℂ)).re := by
    rw [Complex.ofReal_re]
    exact (neg_neg_of_pos ha).trans_le (le_max_right _ _)
  have hc := (clampedExtension_analytic P a hP _ hz).continuousAt
  have hMap : ContinuousAt (fun r : ℝ => ((max r 0:ℝ):ℂ)) s := by fun_prop
  have hc' : ContinuousAt (fun r : ℝ => clampedExtension P ((max r 0:ℝ):ℂ)) s :=
    ContinuousAt.comp' (g := clampedExtension P) (f := fun r : ℝ => ((max r 0:ℝ):ℂ)) hc hMap
  change ContinuousAt (fun r : ℝ => (clampedExtension P ((max r 0:ℝ):ℂ)).re) s
  exact ContinuousAt.comp' (g := Complex.re) Complex.continuous_re.continuousAt hc' 

private theorem inverse_kernel_integrable (P : Measure ℝ) [IsProbabilityMeasure P]
    (a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (hP : ∀ᵐ t ∂P, a ≤ t) :
    Integrable (fun t : ℝ => (t+s)⁻¹) P := by
  apply (integrable_const ((a+s)⁻¹ : ℝ)).mono' (by fun_prop)
  filter_upwards [hP] with t ht
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ t+s)), ← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private theorem ratio_scalar_rewrite (P : Measure ℝ) (a s : ℝ)
    (ha : 0 < a) (hs : 0 ≤ s) (hP : ∀ᵐ t ∂P, a ≤ t) :
    (fun t : ℝ => t/(t+s)) =ᵐ[P] fun t => 1-s*(t+s)⁻¹ := by
  filter_upwards [hP] with t ht
  have h : 0 < t+s := by linarith
  field_simp [h.ne']
  ring

/-- Identifies the chosen spacelike profile with the actual real spectral
average in rev:H. The auxiliary resolvent has no interpretation as a new channel. -/
theorem actual_spacelikeH_eq_average (P : Measure ℝ) [IsProbabilityMeasure P] (a s : ℝ)
    (ha : 0 < a) (hs : 0 ≤ s) (hP : ∀ᵐ t ∂P, a ≤ t) :
    spacelikeH P s = ∫ t : ℝ, t/(t+s) ∂P := by
  unfold spacelikeH clampedExtension
  rw [max_eq_left hs, resolventTransform_apply]
  have he : resolvent (R := ℝ) (-(s:ℂ)) = fun t : ℝ => (((t+s)⁻¹:ℝ):ℂ) := by
    funext t
    simp [resolvent, Ring.inverse_eq_inv', sub_neg_eq_add]
  rw [he, integral_complex_ofReal]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  rw [integral_congr_ae (ratio_scalar_rewrite P a s ha hs hP),
    integral_sub (integrable_const _) ((inverse_kernel_integrable P a s ha hs hP).const_mul s),
    integral_const_mul, integral_const]
  simp

theorem actual_spacelikeH_pos (P : Measure ℝ) [IsProbabilityMeasure P] (a s : ℝ)
    (ha : 0 < a) (hs : 0 ≤ s) (hP : ∀ᵐ t ∂P, a ≤ t) : 0 < spacelikeH P s := by
  rw [actual_spacelikeH_eq_average P a s ha hs hP]
  have hi := ((integrable_const (1:ℝ)).sub
    ((inverse_kernel_integrable P a s ha hs hP).const_mul s)).congr
      (ratio_scalar_rewrite P a s ha hs hP).symm
  have hbound : (fun _ : ℝ => a/(a+s)) ≤ᵐ[P] fun t => t/(t+s) := by
    filter_upwards [hP] with t ht
    apply (div_le_div_iff₀ (by linarith : 0 < a+s) (by linarith : 0 < t+s)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) hs]
  have hle := integral_mono_ae (integrable_const _) hi hbound
  have hpu : P.real univ = 1 := by simp [measureReal_def]
  rw [integral_const, hpu, one_smul] at hle
  exact (div_pos ha (by linarith : 0 < a+s)).trans_le hle

/-- The no-go now consumes the actual normalized measured clamped law
using its positive gapped probability measure, not abstract real analyticity. -/
theorem measured_profile_not_analytic (P : Measure ℝ) [IsProbabilityMeasure P]
    (a g χ b F : ℝ) (ha : 0 < a) (hb : 0 < b) (hF : 0 < F) (hg : g ≠ 0) (hχ : χ ≠ 0)
    (hP : ∀ᵐ t ∂P, a ≤ t) (hq : canonicalQ χ b F (spacelikeH P) b ≠ 0) :
    ¬ AnalyticAt ℝ (releaseProfile g χ b F (spacelikeH P)) b :=
  normalized_profile_not_analytic g χ b F _ hg hχ hb hF
    (actual_spacelikeH_pos P a b ha hb.le hP).ne'
    (actual_spacelikeH_continuous P a ha hP) (actual_spacelikeH_analytic P a b ha hb hP) hq

#print axioms actual_spacelikeH_analytic
#print axioms actual_spacelikeH_continuous
#print axioms actual_spacelikeH_eq_average
#print axioms actual_spacelikeH_pos
#print axioms measured_profile_not_analytic

/-- The leading power also holds directly for the measured spectrum. -/
theorem measured_threshold_littleO (P : Measure ℝ) [IsProbabilityMeasure P]
    (a χ b F : ℝ) (ha : 0 < a) (hb : 0 < b) (hF : 0 < F)
    (hP : ∀ᵐ t ∂P, a ≤ t) :
    (fun δ : ℝ => canonicalQ χ b F (spacelikeH P) (b+δ) - belowQ χ F (spacelikeH P) (b+δ) +
      (2*χ*spacelikeH P b^2)/(7*(1920*Real.pi^2)*F*b^((5:ℝ)/2))*(max δ 0)^((7:ℝ)/2))
      =o[𝓝 (0:ℝ)] (fun δ => |δ|^((7:ℝ)/2)) :=
  canonicalQ_threshold_littleO χ b F _ hb hF (actual_spacelikeH_continuous P a ha hP)

#print axioms measured_threshold_littleO

section Fourier
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Complex line continuation of a Fourier kernel with an integrable amplitude. -/
def exponentialIntegral (μ : Measure Ω) (A f : Ω → ℂ) (z : ℂ) : ℂ :=
  ∫ x, Complex.exp (z*A x)*f x ∂μ

private theorem norm_exp_mul_bound (z A : ℂ) (M L : ℝ)
    (hz : ‖z‖ ≤ L) (hA : ‖A‖ ≤ M) :
    ‖Complex.exp (z*A)‖ ≤ Real.exp (L*M) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  exact (Complex.re_le_norm (z*A)).trans (by
    rw [norm_mul]
    exact mul_le_mul hz hA (norm_nonneg _) ((norm_nonneg z).trans hz))

/-- A bounded exponential frequency on the support of any actual L¹
amplitude gives an entire Bochner integral. The measure may have atoms,
the amplitude can be complex, and no positivity of the Fourier transform
or distributional Paley--Wiener theorem is used. -/
theorem bounded_frequency_entire (μ : Measure Ω) (A f : Ω → ℂ) (M : ℝ)
    (hA : Measurable A) (hf : Integrable f μ)
    (hAb : ∀ᵐ x ∂μ, f x ≠ 0 → ‖A x‖ ≤ M) :
    AnalyticOnNhd ℂ (exponentialIntegral μ A f) univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  intro z _
  let L := ‖z‖+1
  let C := Real.exp (L*M)
  have hfm := hf.aestronglyMeasurable
  have hzbound (w : ℂ) (hw : w ∈ Metric.ball z 1) : ‖w‖ ≤ L := by
    have hd := (Metric.mem_ball.mp hw).le
    rw [dist_eq_norm] at hd
    calc
      ‖w‖ = ‖(w-z)+z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w-z‖+‖z‖ := norm_add_le _ _
      _ ≤ L := by dsimp [L]; linarith
  have hi : Integrable (fun x => Complex.exp (z*A x)*f x) μ := by
    apply (hf.norm.const_mul C).mono' (by fun_prop)
    filter_upwards [hAb] with x hx
    by_cases hfx : f x = 0
    · simp [hfx]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_exp_mul_bound z (A x) M L (hzbound z (Metric.mem_ball_self zero_lt_one)) (hx hfx))
        (norm_nonneg _)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (bound := fun x => (C*M)*‖f x‖)
    (F := fun w x => Complex.exp (w*A x)*f x)
    (F' := fun w x => (Complex.exp (w*A x)*A x)*f x)
    (Metric.ball_mem_nhds z zero_lt_one)
    (.of_forall fun w => by fun_prop) hi (by fun_prop) ?_ (hf.norm.const_mul (C*M)) ?_
  · exact hderiv.2.differentiableAt.differentiableWithinAt
  · filter_upwards [hAb] with x hx w hw
    by_cases hfx : f x = 0
    · simp [hfx]
    · rw [norm_mul, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul (norm_exp_mul_bound w (A x) M L (hzbound w hw) (hx hfx))
        (hx hfx) (norm_nonneg _) (Real.exp_pos _).le
  · apply ae_of_all
    intro x w _
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id w).mul_const (A x)).cexp.mul_const (f x))

/-- The line variable X may be any continuous transverse projection.
Restricting support to a compact spatial set bounds its frequencies. -/
def fourierLine (μ : Measure Ω) (X : Ω → ℝ) (f : Ω → ℂ) (z : ℂ) : ℂ :=
  exponentialIntegral μ (fun x => (-(2*(Real.pi:ℂ))*Complex.I)*(X x:ℂ)) f z

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

theorem compact_L1_fourierLine_entire (μ : Measure Ω) (X : Ω → ℝ) (f : Ω → ℂ)
    (K : Set Ω) (hK : IsCompact K) (hX : Continuous X) (hf : Integrable f μ)
    (hs : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ K) :
    AnalyticOnNhd ℂ (fourierLine μ X f) univ := by
  let A : Ω → ℂ := fun x => (-(2*(Real.pi:ℂ))*Complex.I)*(X x:ℂ)
  have hA : Continuous A := by unfold A; fun_prop
  obtain ⟨M,hM⟩ := ((hK.image hA.norm).bddAbove)
  apply bounded_frequency_entire μ A f (max M 0) hA.measurable hf
  filter_upwards [hs] with x hx hfx
  exact (hM (mem_image_of_mem (fun y => ‖A y‖) (hx hfx))).trans (le_max_left _ _)

/-- Finite positive compactly supported measures are included, even without a
Lebesgue density. More generally the previous theorem includes complex L¹
densities. Neither statement is the general compact-distribution theorem. -/
theorem compact_finite_measure_fourierLine_entire (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (K : Set Ω) (hK : IsCompact K) (hX : Continuous X) (hs : ∀ᵐ x ∂μ, x∈K) :
    AnalyticOnNhd ℂ (fourierLine μ X (fun _ => 1)) univ :=
  compact_L1_fourierLine_entire μ X _ K hK hX (integrable_const _) (hs.mono fun _ hx _ => hx)

/-- No compact-support L¹ realization of the particular instantaneous release
coordinates on a transverse line, even if the matching is only local and
only in the real quadrature of the complex Fourier amplitude. -/
theorem no_compact_L1_transverse_profile (μ : Measure Ω) (X : Ω → ℝ) (f : Ω → ℂ)
    (K : Set Ω) (hK : IsCompact K) (hX : Continuous X) (hf : Integrable f μ)
    (hsupp : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ K)
    (g χ b F y k : ℝ) (H : ℝ → ℝ) (hy : 0 < y) (hy' : y < 1) (hk : 0 < k)
    (hs : k^2/(y*(1-y)) = b) (hg : g ≠ 0) (hχ : χ ≠ 0) (hb : 0 < b)
    (hF : 0 < F) (hHb : H b ≠ 0) (hH : Continuous H) (han : AnalyticAt ℝ H b)
    (hq : canonicalQ χ b F H b ≠ 0) :
    ¬ ((fun r : ℝ => (fourierLine μ X f (r:ℂ)).re) =ᶠ[𝓝 k]
        fun r => releaseProfile g χ b F H (r^2/(y*(1-y)))) := by
  intro h
  apply transverse_profile_not_analytic g χ b F y k H hy hy' hk hs hg hχ hb hF hHb hH han hq
  have hC := compact_L1_fourierLine_entire μ X f K hK hX hf hsupp (k:ℂ) (mem_univ _)
  have hR : AnalyticAt ℝ (fun r : ℝ => fourierLine μ X f (r:ℂ)) k :=
    (hC.restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt k)
  exact ((Complex.reCLM.analyticAt _).comp hR).congr h

#print axioms bounded_frequency_entire
#print axioms compact_L1_fourierLine_entire
#print axioms compact_finite_measure_fourierLine_entire
#print axioms no_compact_L1_transverse_profile

/-- Integrated measured-response conclusion: the matched physical profile
cannot arise from a compact transverse L¹ amplitude with the stated local
real Fourier readout. It is not a statement about finite-time scattering. -/
theorem no_compact_measured_profile (μ : Measure Ω) (X : Ω → ℝ) (f : Ω → ℂ)
    (K : Set Ω) (hK : IsCompact K) (hX : Continuous X) (hf : Integrable f μ)
    (hsupp : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ K)
    (P : Measure ℝ) [IsProbabilityMeasure P] (a g χ b F y k : ℝ)
    (ha : 0 < a) (hy : 0 < y) (hy' : y < 1) (hk : 0 < k)
    (hs : k^2/(y*(1-y)) = b) (hg : g ≠ 0) (hχ : χ ≠ 0) (hb : 0 < b) (hF : 0 < F)
    (hP : ∀ᵐ t ∂P, a ≤ t) (hq : canonicalQ χ b F (spacelikeH P) b ≠ 0) :
    ¬ ((fun r : ℝ => (fourierLine μ X f (r:ℂ)).re) =ᶠ[𝓝 k]
        fun r => releaseProfile g χ b F (spacelikeH P) (r^2/(y*(1-y)))) :=
  no_compact_L1_transverse_profile μ X f K hK hX hf hsupp g χ b F y k (spacelikeH P)
    hy hy' hk hs hg hχ hb hF (actual_spacelikeH_pos P a b ha hb.le hP).ne'
    (actual_spacelikeH_continuous P a ha hP) (actual_spacelikeH_analytic P a b ha hb hP) hq

#print axioms no_compact_measured_profile

end Fourier

end
end SAQG.Release.ProfileThreshold
