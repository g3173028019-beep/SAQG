import Release.PrincipalValue
import Release.Scattering
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! High-energy principal value of the real exchange in rev:growth.
The proof treats both exteriors of a moving symmetric window in one
dominated limit. A decay condition on the actual local slope is explicit;
the microscopic origin of this tail is a separate physical question. -/

namespace SAQG.Release.HighEnergyPV
open MeasureTheory Set Filter Complex
open scoped Topology
open PrincipalValue

private theorem window_eq_Ioo (s r : ℝ) : window s r = Ioo (s-r) (s+r) := by
  ext y
  change |y-s| < r ↔ s-r < y ∧ y < s+r
  rw [abs_lt]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨a,b⟩
    exact ⟨by linarith, by linarith⟩

private theorem window_measurable (s r : ℝ) : MeasurableSet (window s r) := by
  rw [window_eq_Ioo]
  exact measurableSet_Ioo

private theorem integrable_weighted (w : ℝ → ℝ) (hw : Integrable w) (hm : Measurable w) :
    Integrable (fun y : ℝ => w y/(1+|y|)) := by
  refine hw.norm.mono' ((hm.div (by fun_prop)).aestronglyMeasurable) (ae_of_all _ ?_)
  intro y
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1+|y|)]
  exact div_le_self (abs_nonneg _) (by linarith [abs_nonneg y])

noncomputable def exteriorKernel (w : ℝ → ℝ) (s y : ℝ) : ℝ :=
  (window s (s/2))ᶜ.indicator (fun y => s*w y/(y-s)) y

noncomputable def interiorTerm (w : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ y in window s (s/2), s*remainder w s (s/2) y

private theorem exterior_bound (w : ℝ → ℝ) (s y : ℝ) (hs : 0 < s) :
    ‖exteriorKernel w s y‖ ≤ 2*‖w y‖ := by
  by_cases h : y ∈ (window s (s/2))ᶜ
  · have hb : s/2 ≤ |y-s| := le_of_not_gt h
    have hp : 0 < |y-s| := lt_of_lt_of_le (by positivity : 0 < s/2) hb
    rw [exteriorKernel, indicator_of_mem h, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos hs]
    apply (div_le_iff₀ hp).2
    have hm := mul_le_mul_of_nonneg_right (show s ≤ 2*|y-s| by linarith) (abs_nonneg (w y))
    linarith
  · simp [exteriorKernel, indicator_of_notMem h]

private theorem exterior_pointwise (w : ℝ → ℝ) (y : ℝ) :
    Tendsto (fun s : ℝ => exteriorKernel w s y) atTop (𝓝 (-w y)) := by
  have hinv : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero
  have hden := (hinv.const_mul y).sub_const 1
  have hs := (hden.inv₀ (show y*(0:ℝ)-1 ≠ 0 by norm_num)).mul_const (w y)
  have ht : Tendsto (fun s : ℝ => (y*s⁻¹-1)⁻¹*w y) atTop (𝓝 (-w y)) := by simpa using hs
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2*|y|+1)] with s hs
  have hy : y ≤ |y| := le_abs_self y
  have hy0 := abs_nonneg y
  have hpos : 0 < s := by linarith
  have hy' : y < s := by linarith
  have hb : y ∈ (window s (s/2))ᶜ := by
    change ¬ |y-s| < s/2
    rw [abs_of_neg (sub_neg.mpr hy')]
    linarith
  rw [exteriorKernel, indicator_of_mem hb]
  have hne : y-s ≠ 0 := (sub_neg.mpr hy').ne
  have he : y*s⁻¹-1 = (y-s)/s := by field_simp [hpos.ne']
  rw [he, inv_div]
  ring

/-- A single true dominated limit treats both outside intervals: once
outside the moving symmetric window the scaled resolvent is bounded by
2, and at any fixed y it tends to −1. -/
theorem exterior_tends_to_mass (w : ℝ → ℝ) (hw : Integrable w) (hm : Measurable w) :
    Tendsto (fun s : ℝ => ∫ y : ℝ, exteriorKernel w s y) atTop
      (𝓝 (-(∫ y : ℝ, w y))) := by
  rw [← integral_neg]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => 2*‖w y‖)
  · refine .of_forall fun s => ?_
    exact (((hm.const_mul s).div (by fun_prop)).indicator
      (window_measurable s (s/2)).compl).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact ae_of_all _ (exterior_bound w s · hs)
  · exact hw.norm.const_mul 2
  · exact ae_of_all _ (exterior_pointwise w)

private theorem near_remainder_bound (w : ℝ → ℝ) (s r L y : ℝ) (hL : 0 ≤ L)
    (hy : y ∈ window s r) (hlip : ∀ x, |x-s| < r → |w x-w s| ≤ L*|x-s|) :
    ‖remainder w s r y‖ ≤ L := by
  rw [remainder, show constantCore s r (w s) y = w s from indicator_of_mem hy _]
  by_cases h : y-s = 0
  · simp [h, hL]
  · rw [Real.norm_eq_abs, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr h)).2 (hlip y hy)

/-- Exact measure of the moving window gives the quantitative bound
after scaling the interior error by s: its absolute value is ≤s²L(s). -/
theorem interior_bound (w : ℝ → ℝ) (s L : ℝ) (hs : 0 < s) (hL : 0 ≤ L)
    (hw : Integrable w) (hm : Measurable w)
    (hlip : ∀ y, |y-s| < s/2 → |w y-w s| ≤ L*|y-s|) :
    ‖interiorTerm w s‖ ≤ s^2*L := by
  have hI := (remainder_integrable w s (s/2) L (by positivity) hL hm hlip
    (integrable_weighted w hw hm)).const_mul s
  have hv : volume (window s (s/2)) = ENNReal.ofReal s := by
    rw [window_eq_Ioo, Real.volume_Ioo]
    congr 1
    ring
  have hv' : volume.real (window s (s/2)) = s := by
    rw [Measure.real, hv, ENNReal.toReal_ofReal hs.le]
  have hconst : IntegrableOn (fun _ : ℝ => s*L) (window s (s/2)) :=
    integrableOn_const (by rw [hv]; exact ENNReal.ofReal_ne_top)
  unfold interiorTerm
  calc ‖∫ y in window s (s/2), s * remainder w s (s/2) y‖ ≤
       ∫ y in window s (s/2), ‖s * remainder w s (s/2) y‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ in window s (s/2), s*L := by
      apply integral_mono_ae hI.integrableOn.norm hconst
      refine (ae_restrict_iff' (window_measurable s (s/2))).2 (ae_of_all _ ?_)
      intro y hy
      change ‖s*remainder w s (s/2) y‖ ≤ s*L
      rw [norm_mul, Real.norm_eq_abs s, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left (near_remainder_bound w s (s/2) L y hL hy hlip) hs.le
    _ = _ := by rw [setIntegral_const, hv', smul_eq_mul]; ring

private theorem scaled_pv_split (w : ℝ → ℝ) (s L : ℝ) (hs : 0 < s) (hL : 0 ≤ L)
    (hw : Integrable w) (hm : Measurable w)
    (hlip : ∀ y, |y-s| < s/2 → |w y-w s| ≤ L*|y-s|) :
    s*principalValue w s (s/2) = interiorTerm w s + ∫ y, exteriorKernel w s y := by
  have hI := (remainder_integrable w s (s/2) L (by positivity) hL hm hlip
    (integrable_weighted w hw hm)).const_mul s
  unfold principalValue interiorTerm
  rw [← integral_const_mul, ← integral_add_compl (window_measurable s (s/2)) hI,
    ← integral_indicator (window_measurable s (s/2)).compl]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ (fun y => ?_)
  change ((window s (s/2))ᶜ.indicator (fun z => s*remainder w s (s/2) z)) y =
    exteriorKernel w s y
  by_cases hy : y ∈ (window s (s/2))ᶜ
  · have hz : constantCore s (s/2) (w s) y = 0 := indicator_of_notMem hy _
    rw [exteriorKernel, indicator_of_mem hy, indicator_of_mem hy, remainder, hz, sub_zero]
    ring
  · rw [exteriorKernel, indicator_of_notMem hy, indicator_of_notMem hy]

/-- The exact real high-energy coefficient is the negative total
exchange weight. The smooth-tail condition is a bound on the actual
one-point slopes, naturally supplied by a differentiated density tail;
it is not a new assumption on the principal-value transform itself. -/
theorem high_energy_pv (w L : ℝ → ℝ) (hw : Integrable w) (hm : Measurable w)
    (hloc : ∀ᶠ s : ℝ in atTop, 0 ≤ L s ∧ ∀ y, |y-s| < s/2 → |w y-w s| ≤ L s*|y-s|)
    (hsmall : Tendsto (fun s : ℝ => s^2*L s) atTop (𝓝 0)) :
    Tendsto (fun s : ℝ => s*principalValue w s (s/2)) atTop (𝓝 (-(∫ y : ℝ, w y))) := by
  have hNear : Tendsto (interiorTerm w) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall (fun s => norm_nonneg (interiorTerm w s))) ?_ hsmall
    filter_upwards [hloc, eventually_gt_atTop (0:ℝ)] with s h hs
    exact interior_bound w s (L s) hs h.1 hw hm h.2
  have hPair := hNear.add (exterior_tends_to_mass w hw hm)
  rw [zero_add] at hPair
  apply hPair.congr'
  filter_upwards [hloc, eventually_gt_atTop (0:ℝ)] with s h hs
  exact (scaled_pv_split w s (L s) hs h.1 hw hm h.2).symm

#print axioms exterior_tends_to_mass
#print axioms interior_bound
#print axioms high_energy_pv
private theorem moving_slope_of_derivative (w : ℝ → ℝ) (s L : ℝ) (hs : 0 < s)
    (hd : ∀ y ∈ window s (s/2), DifferentiableAt ℝ w y)
    (hb : ∀ y ∈ window s (s/2), |deriv w y| ≤ L) :
    ∀ y, |y-s| < s/2 → |w y-w s| ≤ L*|y-s| := by
  have hconv : Convex ℝ (window s (s/2)) := by
    rw [window_eq_Ioo]
    exact convex_Ioo _ _
  have hcenter : s ∈ window s (s/2) := by
    change |s-s| < s/2
    simp [hs]
  intro y hy
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hd y hy).hasDerivAt.hasDerivWithinAt)
    (fun y hy => by simpa only [Real.norm_eq_abs] using hb y hy)
    hconv hcenter (show y ∈ window s (s/2) from hy)

/-- The literal differentiated smooth-tail hypothesis used in rev:growth
suffices for the moving-window premise. Its derivative is not inferred
from a big-O bound on the undifferentiated density. -/
theorem high_energy_pv_smooth (w : ℝ → ℝ) (hw : Integrable w) (hm : Measurable w)
    (hd : ∀ᶠ y : ℝ in atTop, DifferentiableAt ℝ w y)
    (hderiv : Tendsto (fun y : ℝ => y^2*|deriv w y|) atTop (𝓝 0)) :
    Tendsto (fun s : ℝ => s*principalValue w s (s/2)) atTop (𝓝 (-(∫ y : ℝ, w y))) := by
  have hWindow (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ s : ℝ in atTop, ∃ L : ℝ, 0 ≤ L ∧ s^2*L < ε ∧
        ∀ y, |y-s| < s/2 → |w y-w s| ≤ L*|y-s| := by
    have hGate := hd.and (hderiv.eventually (gt_mem_nhds (show (0:ℝ) < ε/8 by positivity)))
    obtain ⟨Y,hY⟩ := eventually_atTop.1 hGate
    filter_upwards [eventually_gt_atTop (max (0:ℝ) (2*Y))] with s hs
    have hs0 : 0 < s := (le_max_left _ _).trans_lt hs
    have hsY : 2*Y < s := (le_max_right _ _).trans_lt hs
    let L := ε/(2*s^2)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hLrate : s^2*L < ε := by
      calc s^2*L = ε/2 := by dsimp [L]; field_simp [hs0.ne']
           _ < ε := by linarith
    have hloc (y : ℝ) (hy : y ∈ window s (s/2)) : s/2 < y ∧ Y ≤ y := by
      have hh := (abs_lt.mp (show |y-s| < s/2 from hy)).1
      exact ⟨by linarith, by linarith⟩
    refine ⟨L, hL, hLrate, moving_slope_of_derivative w s L hs0 ?_ ?_⟩
    · intro y hy
      exact (hY y (hloc y hy).2).1
    · intro y hy
      have hy' := (hloc y hy).1
      have hpos : 0 < y := by linarith
      have hs2 : s^2 ≤ 4*y^2 := by
        nlinarith [mul_nonneg (show 0 ≤ 2*y-s by linarith) (show 0 ≤ 2*y+s by positivity)]
      have hDy : y^2*|deriv w y| < ε/8 := (hY y (hloc y hy).2).2
      have hc := mul_le_mul_of_nonneg_right hs2 (abs_nonneg (deriv w y))
      dsimp [L]
      apply (le_div_iff₀ (by positivity : 0 < 2*s^2)).2
      linarith
  have hNear : Tendsto (interiorTerm w) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hWindow ε hε, eventually_gt_atTop (0:ℝ)] with s he hs
    obtain ⟨L, hL, hLrate, hloc⟩ := he
    simpa only [dist_zero_right] using
      (interior_bound w s L hs hL hw hm hloc).trans_lt hLrate
  have hPair := hNear.add (exterior_tends_to_mass w hw hm)
  rw [zero_add] at hPair
  apply hPair.congr'
  filter_upwards [hWindow 1 (by norm_num), eventually_gt_atTop (0:ℝ)] with s he hs
  obtain ⟨L, hL, _, hloc⟩ := he
  exact (scaled_pv_split w s L hs hL hw hm hloc).symm

/-- `32π(2·2+1)` divides the P₂ amplitude in rev:elastic. -/
noncomputable def spinTwo (w : ℝ → ℝ) (F s : ℝ) : ℂ :=
  (((s^6/(1920*Real.pi*F^2):ℝ)):ℂ) *
    ((principalValue w s (s/2):ℂ) + (↑(Real.pi*w s):ℂ)*I)

/-- This is the actual lower-lip spin-two coefficient, not an observable
identified with its real part by definition. -/
theorem spin_two_lower_lip (w : ℝ → ℝ) (F s L : ℝ) (hs : 0 < s) (hL : 0 ≤ L)
    (hw : Integrable w) (hm : Measurable w)
    (hLip : ∀ y, |y-s| < s/2 → |w y-w s| ≤ L*|y-s|) :
    Tendsto (fun ε : ℝ => (((s^6/(1920*Real.pi*F^2):ℝ)):ℂ)*Boundary.stieltjes w s ε)
      (𝓝[>] (0:ℝ)) (𝓝 (spinTwo w F s)) := by
  exact (stieltjes_full_boundary w s (s/2) L (by positivity) hL hm hLip
    (integrable_weighted w hw hm)).const_mul _

/-- rev:growth: exact real coefficient `−𝒢₀/(1920πF²)` for the
candidate continuum exchange when its genuine differentiated smooth
tail is supplied. This is a fixed-order partial-wave statement. -/
theorem spin_two_high_energy (w : ℝ → ℝ) (F : ℝ) (hF : 0 < F)
    (hw : Integrable w) (hm : Measurable w)
    (hd : ∀ᶠ y : ℝ in atTop, DifferentiableAt ℝ w y)
    (hderiv : Tendsto (fun y : ℝ => y^2*|deriv w y|) atTop (𝓝 0)) :
    Tendsto (fun s : ℝ => (spinTwo w F s).re/s^5) atTop
      (𝓝 (-(∫ y : ℝ, w y)/(1920*Real.pi*F^2))) := by
  apply ((high_energy_pv_smooth w hw hm hd hderiv).div_const
    (1920*Real.pi*F^2)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  simp only [spinTwo, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
  have hden : 1920*Real.pi*F^2 ≠ 0 := ne_of_gt (by positivity)
  field_simp [hden, hs.ne']

/-- The very same positive spectral weight `g²n` from the optical
coefficient can yield weak formation while the specified real
fixed-order extrapolation eventually exits the elastic unitarity disk.
No claim about an exact strong-coupling phase shift follows. -/
theorem elastic_smooth_tail_exits_disk (g n : ℝ → ℝ) (F : ℝ) (hF : 0 < F)
    (hw : Integrable (fun y => g y^2*n y)) (hm : Measurable (fun y => g y^2*n y))
    (hpos : 0 < ∫ y : ℝ, g y^2*n y)
    (hd : ∀ᶠ y : ℝ in atTop, DifferentiableAt ℝ (fun t => g t^2*n t) y)
    (hderiv : Tendsto (fun y : ℝ => y^2*|deriv (fun t => g t^2*n t) y|) atTop (𝓝 0)) :
    ∀ᶠ s : ℝ in atTop, ¬ ‖1+2*I*spinTwo (fun y => g y^2*n y) F s‖ ≤ 1 := by
  have h := spin_two_high_energy (fun y => g y^2*n y) F hF hw hm hd hderiv
  have hC : 0 < (∫ y : ℝ, g y^2*n y)/(1920*Real.pi*F^2) := div_pos hpos (by positivity)
  rw [neg_div] at h
  exact Scattering.growth_exits_disk _ _ hC h

#print axioms high_energy_pv_smooth
#print axioms spin_two_lower_lip
#print axioms spin_two_high_energy
#print axioms elastic_smooth_tail_exits_disk

/-- A nonzero spacelike mixed readout of the same absolutely continuous
spectral channel entails strict positivity of its total elastic weight.
This is the nonzero-weight step of rev:square in density variables. -/
theorem positive_elastic_weight_of_mixed_readout (g n v : ℝ → ℝ)
    (hn : 0 ≤ᵐ[volume] n) (hw : Integrable (fun y => g y^2*n y))
    (hread : (∫ y : ℝ, v y*(g y*n y)) ≠ 0) :
    0 < ∫ y : ℝ, g y^2*n y := by
  have hnn : 0 ≤ᵐ[volume] (fun y => g y^2*n y) := hn.mono (fun y hy =>
    mul_nonneg (sq_nonneg _) hy)
  by_contra! hh
  have hzero : (∫ y : ℝ, g y^2*n y) = 0 := le_antisymm hh (integral_nonneg_of_ae hnn)
  have ha := (integral_eq_zero_iff_of_nonneg_ae hnn hw).1 hzero
  apply hread
  have hx : (fun y => v y*(g y*n y)) =ᵐ[volume] (fun _ : ℝ => (0:ℝ)) := by
    filter_upwards [ha] with y hy
    change g y^2*n y = 0 at hy
    rcases mul_eq_zero.mp hy with hg | hnzero
    · have hz : g y = 0 := by
        by_contra hneq
        exact pow_ne_zero 2 hneq hg
      simp [hz]
    · simp [hnzero]
  simpa using integral_congr_ae hx

theorem elastic_smooth_tail_exits_disk_of_readout
    (g n v : ℝ → ℝ) (F : ℝ) (hF : 0 < F) (hn : 0 ≤ᵐ[volume] n)
    (hw : Integrable (fun y => g y^2*n y)) (hm : Measurable (fun y => g y^2*n y))
    (hread : (∫ y : ℝ, v y*(g y*n y)) ≠ 0)
    (hd : ∀ᶠ y : ℝ in atTop, DifferentiableAt ℝ (fun t => g t^2*n t) y)
    (hderiv : Tendsto (fun y : ℝ => y^2*|deriv (fun t => g t^2*n t) y|) atTop (𝓝 0)) :
    ∀ᶠ s : ℝ in atTop, ¬ ‖1+2*I*spinTwo (fun y => g y^2*n y) F s‖ ≤ 1 :=
  elastic_smooth_tail_exits_disk g n F hF hw hm
    (positive_elastic_weight_of_mixed_readout g n v hn hw hread) hd hderiv

#print axioms positive_elastic_weight_of_mixed_readout
#print axioms elastic_smooth_tail_exits_disk_of_readout

/-- Undifferentiated bounds from the source directly imply the stated
high-energy estimate for the same squared released density. They do not,
by themselves, provide the differentiated estimate for the PV proof. -/
theorem squared_density_profile (g n : ℝ → ℝ) (G N : ℝ)
    (hg : ∀ᶠ s : ℝ in atTop, |g s| ≤ G*(Real.log s)^2/s^4)
    (hn : ∀ᶠ s : ℝ in atTop, 0 ≤ n s ∧ n s ≤ N/(Real.log s)^2) :
    ∀ᶠ s : ℝ in atTop, 0 ≤ g s^2*n s ∧
      g s^2*n s ≤ G^2*N*(Real.log s)^2/s^8 := by
  filter_upwards [hg, hn, eventually_gt_atTop (1:ℝ)] with s hg hn hs
  have hs0 : 0 < s := by linarith
  have hl : 0 < Real.log s := Real.log_pos hs
  have hgb := pow_le_pow_left₀ (abs_nonneg (g s)) hg 2
  rw [sq_abs] at hgb
  refine ⟨mul_nonneg (sq_nonneg _) hn.1, ?_⟩
  calc g s^2*n s ≤ (G*(Real.log s)^2/s^4)^2 * n s := mul_le_mul_of_nonneg_right hgb hn.1
    _ ≤ (G*(Real.log s)^2/s^4)^2 * (N/(Real.log s)^2) :=
      mul_le_mul_of_nonneg_left hn.2 (sq_nonneg _)
    _ = _ := by field_simp [hs0.ne', hl.ne']

/-- Exact vanishing of the forward absorptive coefficient under the
source's two undifferentiated profile bounds. -/
theorem absorption_tends_to_zero (g n : ℝ → ℝ) (F G N : ℝ) (hF : 0 < F)
    (hg : ∀ᶠ s : ℝ in atTop, |g s| ≤ G*(Real.log s)^2/s^4)
    (hn : ∀ᶠ s : ℝ in atTop, 0 ≤ n s ∧ n s ≤ N/(Real.log s)^2) :
    Tendsto (fun s : ℝ => Real.pi*s^6/(12*F^2)*g s^2*n s) atTop (𝓝 0) := by
  have hlog : Tendsto (fun s : ℝ => Real.log s/s) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  let C := Real.pi*G^2*N/(12*F^2)
  have hupper : Tendsto (fun s : ℝ => C*(Real.log s/s)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0), mul_zero] using
      (hlog.pow 2).const_mul C
  have hw := squared_density_profile g n G N hg hn
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [hw] with s h
    have hcoef : 0 ≤ Real.pi*s^6/(12*F^2) := div_nonneg
      (mul_nonneg Real.pi_pos.le (by positivity)) (by positivity)
    rw [mul_assoc]
    exact mul_nonneg hcoef h.1
  · filter_upwards [hw, eventually_gt_atTop (0:ℝ)] with s h hs
    calc Real.pi*s^6/(12*F^2)*g s^2*n s =
        (Real.pi*s^6/(12*F^2))*(g s^2*n s) := mul_assoc _ _ _
      _ ≤ (Real.pi*s^6/(12*F^2))*(G^2*N*(Real.log s)^2/s^8) :=
        mul_le_mul_of_nonneg_left h.2 (by positivity)
      _ = C*(Real.log s/s)^2 := by
        dsimp [C]
        field_simp [hF.ne', hs.ne']

#print axioms squared_density_profile
#print axioms absorption_tends_to_zero

end SAQG.Release.HighEnergyPV
