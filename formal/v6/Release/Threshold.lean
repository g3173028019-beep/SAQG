import Release.MetricContinuum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

/-! Threshold at the first supported 11 pair window, pw:ratio, pw:edge
and rev:log. The continuum loading integral is used, not a single-pole
density substituted for the physical cut. -/
namespace SAQG.Release.Threshold
open MeasureTheory Set Filter Complex
open scoped Topology Interval

noncomputable def loadRatio (τ q : ℝ → ℝ) (x h : ℝ) : ℝ :=
  τ h * q (x+τ h) / h

noncomputable def betaWeight (u : ℝ) : ℝ := u / Real.sqrt (1-u)

private theorem reflected_square_image :
    (fun v : ℝ => 1-v^2) '' Ioo (0:ℝ) 1 = Ioo (0:ℝ) 1 := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hp : 0 < v^2 := pow_pos hv.1 2
    have hq : v^2 < 1 := by
      nlinarith [mul_pos (sub_pos.mpr hv.2) (show 0 < 1+v by linarith [hv.1])]
    exact ⟨by linarith, by linarith⟩
  · intro hu
    have h1 : 0 < 1-u := sub_pos.mpr hu.2
    have hv : 0 < Real.sqrt (1-u) := Real.sqrt_pos.mpr h1
    have h2 : (Real.sqrt (1-u))^2 = 1-u := Real.sq_sqrt h1.le
    refine ⟨Real.sqrt (1-u), ⟨hv, ?_⟩, by change 1-(Real.sqrt (1-u))^2 = u; rw [h2]; ring⟩
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ Real.sqrt (1-u)+1 by positivity), hu.1]
  
private theorem reflected_square_inj :
    InjOn (fun v : ℝ => 1-v^2) (Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  exact (sq_eq_sq₀ ha.1.le hb.1.le).mp (by
    change 1-a^2 = 1-b^2 at hab
    linarith)

private theorem reflected_square_deriv (v : ℝ) :
    HasDerivWithinAt (fun t : ℝ => 1-t^2) (-(2*v)) (Ioo (0:ℝ) 1) v := by
  have hsq : HasDerivAt (fun u : ℝ => u^2) (2*v) v := by
    simpa only [show (2:ℕ)-1 = 1 by norm_num, pow_one, Nat.cast_ofNat] using hasDerivAt_pow 2 v
  exact (hsq.const_sub 1).hasDerivWithinAt

private theorem beta_transformed (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
    |-(2*v)| • betaWeight (1-v^2) = 2*(1-v^2) := by
  rw [abs_neg, abs_of_nonneg (show 0 ≤ 2*v from mul_nonneg (by norm_num) hv.1.le), smul_eq_mul, betaWeight,
    show 1-(1-v^2) = v^2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos hv.1]
  field_simp [hv.1.ne']

/-- The endpoint square-root singularity is integrable with respect to
real Lebesgue measure, using the actual reflected square substitution. -/
theorem beta_weight_integrable : IntegrableOn betaWeight (Ioo (0:ℝ) 1) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun v _ => reflected_square_deriv v) reflected_square_inj betaWeight
  rw [reflected_square_image] at h
  apply h.mpr
  refine IntegrableOn.congr_fun ?_ (fun z hz => (beta_transformed z hz).symm) measurableSet_Ioo
  have hp : IntegrableOn (fun z : ℝ => 2*(1-z^2)) (Icc (0:ℝ) 1) :=
    (show Continuous (fun z : ℝ => 2*(1-z^2)) by fun_prop).continuousOn.integrableOn_Icc
  exact hp.mono_set Ioo_subset_Icc_self

/-- Exact beta normalization in pw:ratio, not an empirical constant. -/
theorem beta_weight_mass : (∫ u in Ioo (0:ℝ) 1, betaWeight u) = 4/3 := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun v _ => reflected_square_deriv v) reflected_square_inj betaWeight
  rw [reflected_square_image] at h
  rw [h, setIntegral_congr_fun measurableSet_Ioo beta_transformed, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hd (v : ℝ) : HasDerivAt (fun u : ℝ => 2*(u-u^3/3)) (2*(1-v^2)) v := by
    have hh := ((hasDerivAt_id v).sub (((hasDerivAt_id v).pow 3).div_const 3)).const_mul 2
    convert hh using 1
    · funext u
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq, show (3:ℕ)-1 = 2 by norm_num, Nat.cast_ofNat, mul_one]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    ((show Continuous (fun v : ℝ => 2*(1-v^2)) by fun_prop).intervalIntegrable 0 1)]
  norm_num

private theorem scaled_positive_limit (u : ℝ) (hu : 0 < u) :
    Tendsto (fun δ : ℝ => δ*u/4) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h : ContinuousWithinAt (fun δ : ℝ => δ*u/4) (Ioi 0) 0 :=
      (show ContinuousAt (fun δ : ℝ => δ*u/4) 0 by fun_prop).continuousWithinAt
    simpa [ContinuousWithinAt] using h
  · filter_upwards [show ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin] with δ hδ
    show 0 < δ*u/4
    positivity

/-- The inverse load coordinate from the first eigencurve delivers the
scale cancellation. This is derived from its nonzero derivative,
not supplied as the desired load-ratio limit. -/
theorem load_ratio_limit (lam q τ : ℝ → ℝ) (x : ℝ)
    (hq0 : 0 < q x) (hDeriv : HasDerivAt lam (q x) x) (hq : ContinuousAt q x)
    (hτ0 : Tendsto τ (𝓝[>] (0:ℝ)) (𝓝 0))
    (hτ : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0 < τ h ∧ lam (x+τ h)-lam x = h) :
    Tendsto (loadRatio τ q x) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hτright : Tendsto τ (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ0 (hτ.mono fun _ h => h.1)
  have hS := hDeriv.tendsto_slope_zero_right.comp hτright
  have hS' : Tendsto (fun h : ℝ => (lam (x+τ h)-lam x)/τ h) (𝓝[>] (0:ℝ)) (𝓝 (q x)) := by
    change Tendsto (fun h : ℝ => (τ h)⁻¹ • (lam (x+τ h)-lam x)) (𝓝[>] (0:ℝ))
      (𝓝 (q x)) at hS
    simpa only [smul_eq_mul, div_eq_inv_mul] using hS
  have hx : Tendsto (fun h => x+τ h) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    simpa only [add_zero] using hτ0.const_add x
  have hh := (hq.tendsto.comp hx).div hS' hq0.ne'
  have ht : Tendsto (fun h => q (x+τ h)/((lam (x+τ h)-lam x)/τ h))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
    change Tendsto (fun h : ℝ => q (x+τ h)/((lam (x+τ h)-lam x)/τ h))
      (𝓝[>] (0:ℝ)) (𝓝 (q x/q x)) at hh
    rwa [div_self hq0.ne'] at hh
  refine ht.congr' (hτ.mono (fun h hh => ?_))
  rw [hh.2, div_div_eq_mul_div, loadRatio, mul_comm (q (x+τ h))]

/-- Pass the measured load cancellation through the genuine normalized
singular quadrature. Only local boundedness near the edge is derived
from the pointwise limit; no global `L∞` condition is imposed. -/
theorem convolution_at_opening (R : ℝ → ℝ) (hR : Measurable R)
    (hLim : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun δ : ℝ => ∫ u in Ioo (0:ℝ) 1, betaWeight u*R (δ*u/4))
      (𝓝[>] (0:ℝ)) (𝓝 (4/3)) := by
  have hb : {t : ℝ | ‖R t‖ < 2} ∈ 𝓝[>] (0:ℝ) :=
    hLim.norm.eventually (gt_mem_nhds (show ‖(1:ℝ)‖ < 2 by norm_num))
  obtain ⟨r, hr, hb'⟩ := Metric.mem_nhdsWithin_iff.mp hb
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), δ < r := nhdsWithin_le_nhds (gt_mem_nhds hr)
  rw [← beta_weight_mass]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => 2*‖betaWeight u‖)
    ?_ ?_ (beta_weight_integrable.norm.const_mul 2) ?_
  · exact .of_forall fun δ => ((show Measurable betaWeight by unfold betaWeight; fun_prop).mul
      (hR.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [hδ, show ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin] with δ hd hpos
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ ?_)
    intro u hu
    have hh0 : 0 < δ*u/4 := div_pos (mul_pos hpos hu.1) (by norm_num)
    have hh1 : δ*u/4 < r := by
      nlinarith [mul_pos hpos (show 0 < 1-u by linarith [hu.2])]
    have hB : ‖R (δ*u/4)‖ < 2 := hb' ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]; exact hh1, hh0⟩
    change ‖betaWeight u * R (δ*u/4)‖ ≤ 2*‖betaWeight u‖
    rw [norm_mul, mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hB.le (norm_nonneg _)
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ ?_)
    intro u hu
    have h := (hLim.comp (scaled_positive_limit u hu.1)).const_mul (betaWeight u)
    simpa only [Function.comp_apply, mul_one] using h

#print axioms beta_weight_integrable
#print axioms beta_weight_mass
#print axioms load_ratio_limit
#print axioms convolution_at_opening

private theorem linear_window_image (d : ℝ) (hd : 0 < d) :
    (fun u : ℝ => d*u/4) '' Ioo (0:ℝ) 1 = Ioo (0:ℝ) (d/4) := by
  ext h
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hm := mul_lt_mul_of_pos_left hu.2 hd
    exact ⟨div_pos (mul_pos hd hu.1) (by norm_num), by linarith⟩
  · intro hh
    refine ⟨4*h/d, ⟨div_pos (mul_pos (by norm_num) hh.1) hd, ?_⟩, ?_⟩
    · apply (div_lt_iff₀ hd).2
      linarith [hh.2]
    · field_simp [hd.ne']

private theorem linear_window_deriv (d u : ℝ) :
    HasDerivWithinAt (fun u : ℝ => d*u/4) (d/4) (Ioo (0:ℝ) 1) u := by
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id u).const_mul d).div_const 4).hasDerivWithinAt

private theorem linear_window_inj (d : ℝ) (hd : 0 < d) :
    InjOn (fun u : ℝ => d*u/4) (Ioo (0:ℝ) 1) := by
  intro u _ v _ huv
  change d*u/4 = d*v/4 at huv
  exact mul_left_cancel₀ hd.ne' (show d*u = d*v by linarith)

/-- Exact change of variables h=δu/4 in the physical first-window
loading integral after substituting the measured eigencurve. -/
theorem loaded_window_scaling (R : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    (∫ h in Ioo (0:ℝ) (δ/4), h*R h/Real.sqrt (δ-4*h)) =
      (δ*Real.sqrt δ/16) * ∫ u in Ioo (0:ℝ) 1, betaWeight u*R (δ*u/4) := by
  have hv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u _ => linear_window_deriv δ u) (linear_window_inj δ hδ)
    (fun h : ℝ => h*R h/Real.sqrt (δ-4*h))
  rw [linear_window_image δ hδ] at hv
  rw [hv, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro u hu
  have hs := Real.sqrt_pos.mpr hδ
  have h1u : 0 < 1-u := sub_pos.mpr hu.2
  have hsu := Real.sqrt_pos.mpr h1u
  have he : δ-4*(δ*u/4) = δ*(1-u) := by ring
  change |δ/4| • ((δ*u/4)*R (δ*u/4)/Real.sqrt (δ-4*(δ*u/4))) =
    (δ*Real.sqrt δ/16)*(u/Real.sqrt (1-u)*R (δ*u/4))
  rw [abs_of_pos (show 0 < δ/4 by positivity), smul_eq_mul]
  rw [he, Real.sqrt_mul hδ.le]
  have hcoef : δ^2/(16*Real.sqrt δ) = δ*Real.sqrt δ/16 := by
    calc δ^2/(16*Real.sqrt δ) = δ*(Real.sqrt δ)^2/(16*Real.sqrt δ) := by
          simp [Real.sq_sqrt hδ.le, pow_two]
         _ = _ := by field_simp [hs.ne']
  rw [← hcoef]
  field_simp [hs.ne', hsu.ne']
  norm_num
  ring

/-- The actual first-window cut after the load-to-eigengap substitution:
from pw:cut the prefactor is M√s/(8π) and h R(h)=τ q. -/
noncomputable def firstWindowCut (R : ℝ → ℝ) (a M δ : ℝ) : ℝ :=
  M*Real.sqrt (a+δ)/(8*Real.pi) *
    ∫ h in Ioo (0:ℝ) (δ/4), h*R h/Real.sqrt (δ-4*h)

/-- Normalization of the loaded cut before taking any edge limit. -/
theorem loaded_cut_exact (R : ℝ → ℝ) (a M δ : ℝ) (hδ : 0 < δ) :
    firstWindowCut R a M δ =
      (M*Real.sqrt (a+δ)/(128*Real.pi))*(δ*Real.sqrt δ) *
        ∫ u in Ioo (0:ℝ) 1, betaWeight u*R (δ*u/4) := by
  unfold firstWindowCut
  rw [loaded_window_scaling R δ hδ]
  ring

/-- From the genuine loaded density, the leading threshold coefficient
M√a/(96π) is independent of the measured nonzero lowest-mode derivative. -/
theorem loaded_cut_edge_limit (R : ℝ → ℝ) (a M : ℝ) (hM : Measurable R)
    (hR : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun δ : ℝ => firstWindowCut R a M δ/(δ*Real.sqrt δ))
      (𝓝[>] (0:ℝ)) (𝓝 (M*Real.sqrt a/(96*Real.pi))) := by
  have hC : Tendsto (fun δ : ℝ => M*Real.sqrt (a+δ)/(128*Real.pi))
      (𝓝[>] (0:ℝ)) (𝓝 (M*Real.sqrt a/(128*Real.pi))) := by
    have hh : ContinuousWithinAt (fun δ : ℝ => M*Real.sqrt (a+δ)/(128*Real.pi)) (Ioi 0) 0 :=
      (show ContinuousAt (fun δ : ℝ => M*Real.sqrt (a+δ)/(128*Real.pi)) 0 by
        fun_prop).continuousWithinAt
    simpa [ContinuousWithinAt] using hh
  have h := hC.mul (convolution_at_opening R hM hR)
  have hcoef : M*Real.sqrt a/(128*Real.pi)*(4/3) = M*Real.sqrt a/(96*Real.pi) := by
    ring
  rw [hcoef] at h
  apply h.congr'
  filter_upwards [show ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin] with δ hδ
  rw [loaded_cut_exact R a M δ hδ]
  field_simp [hδ.ne', (Real.sqrt_pos.mpr hδ).ne']

/-- The same coefficient specialized to the measured loading curve and
its local inverse; in particular the conclusion is not a premise on ρ. -/
theorem loaded_eigencurve_edge (lam q τ ρ : ℝ → ℝ) (x a M : ℝ)
    (hτM : Measurable τ) (hqM : Measurable q)
    (hq0 : 0 < q x) (hDeriv : HasDerivAt lam (q x) x) (hq : ContinuousAt q x)
    (hτ0 : Tendsto τ (𝓝[>] (0:ℝ)) (𝓝 0))
    (hτ : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0 < τ h ∧ lam (x+τ h)-lam x = h)
    (hρ : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ρ (a+δ) = firstWindowCut (loadRatio τ q x) a M δ) :
    Tendsto (fun δ : ℝ => ρ (a+δ)/(δ*Real.sqrt δ)) (𝓝[>] (0:ℝ))
      (𝓝 (M*Real.sqrt a/(96*Real.pi))) := by
  have hm : Measurable (loadRatio τ q x) := by
    unfold loadRatio
    exact (hτM.mul (hqM.comp (hτM.const_add x))).div measurable_id
  exact (loaded_cut_edge_limit (loadRatio τ q x) a M hm
    (load_ratio_limit lam q τ x hq0 hDeriv hq hτ0 hτ)).congr'
      (hρ.mono (fun δ hh => congrArg (fun r : ℝ => r/(δ*Real.sqrt δ)) hh.symm))

/-- The retarded dimensionless response on the lower lip, K/(Fz) with z=−s. -/
noncomputable def normalizedLip (K : ℝ → ℂ) (F s : ℝ) : ℂ :=
  K s / ((-(F*s):ℝ):ℂ)

private theorem arcsin_ratio_limit :
    Tendsto (fun y : ℝ => Real.arcsin y/y) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h : HasDerivAt Real.arcsin 1 0 := by
    simpa using (Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num))
  simpa only [zero_add, Real.arcsin_zero, sub_zero, smul_eq_mul, div_eq_inv_mul] using
    h.tendsto_slope_zero_right

/-- Convert the **density** threshold into the distinct first-window
**phase** threshold, with exact factor 1/(192π²). A finite negative real
edge value and the lower-lip imaginary normalization are the measured
boundary inputs. No differentiability of the phase is inferred from a
zeroth-order asymptotic. -/
theorem exact_first_window_phase (K : ℝ → ℂ) (ρ : ℝ → ℝ) (a M F Kstar : ℝ)
    (ha : 0 < a) (hM : 0 < M) (hF : 0 < F) (hKstar : Kstar < 0)
    (hK : Tendsto (fun δ : ℝ => K (a+δ)) (𝓝[>] (0:ℝ)) (𝓝 (Kstar:ℂ)))
    (hIm : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ρ (a+δ) = -2*(K (a+δ)).im)
    (hρ : Tendsto (fun δ : ℝ => ρ (a+δ)/(δ*Real.sqrt δ)) (𝓝[>] (0:ℝ))
      (𝓝 (M*Real.sqrt a/(96*Real.pi)))) :
    MetricContinuum.FirstWindowThreshold (normalizedLip K F) a M Kstar := by
  let Q := fun δ : ℝ => ρ (a+δ)/(2*‖K (a+δ)‖)
  let T := fun δ : ℝ => δ*Real.sqrt δ
  have hRe : Tendsto (fun δ : ℝ => (K (a+δ)).re) (𝓝[>] (0:ℝ)) (𝓝 Kstar) := by
    have hc := Complex.continuous_re.continuousAt.tendsto.comp hK
    change Tendsto (fun δ : ℝ => (K (a+δ)).re) (𝓝[>] (0:ℝ)) (𝓝 ((Kstar:ℂ).re)) at hc
    rwa [Complex.ofReal_re] at hc
  have hneg : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), (K (a+δ)).re < 0 :=
    hRe.eventually (gt_mem_nhds hKstar)
  have hn : Tendsto (fun δ : ℝ => 2*‖K (a+δ)‖) (𝓝[>] (0:ℝ)) (𝓝 (2*|Kstar|)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hK.norm.const_mul (2:ℝ)
  have hstar : 0 < |Kstar| := abs_pos.mpr hKstar.ne
  have hposC : 0 < (M*Real.sqrt a/(96*Real.pi))/(2*|Kstar|) := by positivity
  have hRatio : Tendsto (fun δ => Q δ/T δ) (𝓝[>] (0:ℝ))
      (𝓝 ((M*Real.sqrt a/(96*Real.pi))/(2*|Kstar|))) := by
    apply (hρ.div hn (by positivity)).congr'
    exact .of_forall (fun δ => by dsimp [Q, T]; simp only [div_eq_mul_inv]; ring)
  have hT : Tendsto T (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hct : ContinuousWithinAt T (Ioi 0) 0 :=
      (show ContinuousAt T 0 by unfold T; fun_prop).continuousWithinAt
    simpa [ContinuousWithinAt, T] using hct
  have hQ : Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := hRatio.mul hT
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [show ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin] with δ hδ
    exact div_mul_cancel₀ _ (show 0 < T δ by dsimp [T]; positivity).ne'
  have hQpos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < Q δ := by
    filter_upwards [hRatio.eventually (lt_mem_nhds hposC),
      show ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin] with δ h hd
    have hp : 0 < T δ := by dsimp [T]; positivity
    simpa only [zero_mul] using (lt_div_iff₀ hp).mp h
  have hqr : Tendsto Q (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hQ hQpos
  have hlim := ((arcsin_ratio_limit.comp hqr).mul hRatio).div_const Real.pi
  have hC : 1*((M*Real.sqrt a/(96*Real.pi))/(2*|Kstar|))/Real.pi =
      M*Real.sqrt a/(192*Real.pi^2*|Kstar|) := by
    field_simp [Real.pi_ne_zero, hstar.ne']
    norm_num
  rw [hC] at hlim
  apply hlim.congr'
  filter_upwards [show ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin,
    hIm, hneg, hQpos] with δ hd him hre hq
  have hFas : 0 < F*(a+δ) := by positivity
  have hKD : K (a+δ) ≠ 0 := by
    intro hc
    have hz := congrArg Complex.re hc
    exact hre.ne (by simpa using hz)
  have hN : ‖K (a+δ)‖ ≠ 0 := norm_ne_zero_iff.mpr hKD
  have hHr : 0 ≤ (normalizedLip K F (a+δ)).re := by
    rw [normalizedLip, Complex.div_ofReal_re]
    exact (div_pos_of_neg_of_neg hre (neg_lt_zero.mpr hFas)).le
  have hH : (normalizedLip K F (a+δ)).im / ‖normalizedLip K F (a+δ)‖ = Q δ := by
    rw [normalizedLip, Complex.div_ofReal_im, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos hFas]
    change ((K (a+δ)).im/(-(F*(a+δ)))) / (‖K (a+δ)‖/(F*(a+δ))) =
      ρ (a+δ)/(2*‖K (a+δ)‖)
    rw [him]
    field_simp [hFas.ne', hN]
  change Real.arcsin (Q δ)/Q δ*(Q δ/T δ)/Real.pi =
    MetricContinuum.polePhase (normalizedLip K F) (a+δ)/(δ*Real.sqrt δ)
  rw [MetricContinuum.polePhase, Complex.arg, ite_eq_left hHr, hH]
  change Real.arcsin (Q δ)/Q δ*(Q δ/T δ)/Real.pi = Real.arcsin (Q δ)/Real.pi/T δ
  field_simp [hq.ne', (show 0 < T δ by dsimp [T]; positivity).ne', Real.pi_ne_zero]

#print axioms loaded_window_scaling
#print axioms loaded_cut_exact
#print axioms loaded_cut_edge_limit
#print axioms loaded_eigencurve_edge
#print axioms exact_first_window_phase

/-- Before changing coordinates to the measured eigenvalue gap, the
first 11 window integrates the two-load density τ/(ab), the two
eigenvector weights q² and the actual equal-pair square-root denominator.
The source normalization 2π C/(ab)=M/(8π) is already combined. -/
noncomputable def contactWindowCut
    (lam q : ℝ → ℝ) (x a M δ tmax : ℝ) : ℝ :=
  M*Real.sqrt (a+δ)/(8*Real.pi) *
    ∫ t in Ioo (0:ℝ) tmax, t*(q (x+t))^2 /
      Real.sqrt (δ-4*(lam (x+t)-lam x))

/-- The physical h substitution in the first window: one of the q
factors is exactly the Jacobian, so it is not kept in the leading
spectral density as if the load interval were fixed. -/
theorem contact_cut_change_variable
    (lam q τ : ℝ → ℝ) (x a M δ tmax : ℝ)
    (hDiff : ∀ t ∈ Ioo (0:ℝ) tmax, HasDerivAt lam (q (x+t)) (x+t))
    (hq : ∀ t ∈ Ioo (0:ℝ) tmax, 0 ≤ q (x+t))
    (hImg : (fun t : ℝ => lam (x+t)-lam x) '' Ioo 0 tmax = Ioo 0 (δ/4))
    (hInj : InjOn (fun t : ℝ => lam (x+t)-lam x) (Ioo 0 tmax))
    (hInv : ∀ t ∈ Ioo (0:ℝ) tmax, τ (lam (x+t)-lam x) = t) :
    contactWindowCut lam q x a M δ tmax = firstWindowCut (loadRatio τ q x) a M δ := by
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) tmax) :
      HasDerivWithinAt (fun u : ℝ => lam (x+u)-lam x) (q (x+t)) (Ioo 0 tmax) t := by
    have h := ((hDiff t ht).comp t ((hasDerivAt_id t).const_add x)).sub_const (lam x)
    simpa only [id_eq, mul_one, Function.comp_apply] using h.hasDerivWithinAt
  have hCV := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hInj
    (fun h : ℝ => h*loadRatio τ q x h/Real.sqrt (δ-4*h))
  unfold contactWindowCut firstWindowCut
  rw [← hImg, hCV]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have he : lam (x+t)-lam x ∈ Ioo 0 (δ/4) := by
    rw [← hImg]
    exact ⟨t,ht,rfl⟩
  have he0 : 0 < lam (x+t)-lam x := he.1
  have hroot : 0 < Real.sqrt (δ-4*(lam (x+t)-lam x)) :=
    Real.sqrt_pos.mpr (by linarith [he.2])
  simp only [abs_of_nonneg (hq t ht), smul_eq_mul, loadRatio, hInv t ht]
  field_simp [he0.ne', hroot.ne']

#print axioms contact_cut_change_variable

/-- Preparation of the actual first 11 channel's open load window. -/
structure ContactWindowData (lam q τ : ℝ → ℝ) (x δ : ℝ) where
  tmax : ℝ
  deriv : ∀ t ∈ Ioo (0:ℝ) tmax, HasDerivAt lam (q (x+t)) (x+t)
  nonneg : ∀ t ∈ Ioo (0:ℝ) tmax, 0 ≤ q (x+t)
  image : (fun t : ℝ => lam (x+t)-lam x) '' Ioo 0 tmax = Ioo 0 (δ/4)
  inj : InjOn (fun t : ℝ => lam (x+t)-lam x) (Ioo 0 tmax)
  inverse : ∀ t ∈ Ioo (0:ℝ) tmax, τ (lam (x+t)-lam x) = t

/-- End-to-end first-onset phase coefficient from the raw two-load
integral, the measured eigencurve and its inverse. The finite negative
edge value and retarded sign are the only inverse boundary inputs. -/
theorem phase_from_contact_window
    (lam q τ ρ : ℝ → ℝ) (K : ℝ → ℂ) (x a M F Kstar : ℝ)
    (ha : 0 < a) (hM : 0 < M) (hF : 0 < F) (hKstar : Kstar < 0)
    (hτM : Measurable τ) (hqM : Measurable q)
    (hq0 : 0 < q x) (hDeriv : HasDerivAt lam (q x) x) (hq : ContinuousAt q x)
    (hτ0 : Tendsto τ (𝓝[>] (0:ℝ)) (𝓝 0))
    (hτ : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0 < τ h ∧ lam (x+τ h)-lam x = h)
    (hρ : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∃ d : ContactWindowData lam q τ x δ,
      ρ (a+δ) = contactWindowCut lam q x a M δ d.tmax)
    (hK : Tendsto (fun δ : ℝ => K (a+δ)) (𝓝[>] (0:ℝ)) (𝓝 (Kstar:ℂ)))
    (hIm : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ρ (a+δ) = -2*(K (a+δ)).im) :
    MetricContinuum.FirstWindowThreshold (normalizedLip K F) a M Kstar := by
  refine exact_first_window_phase K ρ a M F Kstar ha hM hF hKstar hK hIm
    (loaded_eigencurve_edge lam q τ ρ x a M hτM hqM hq0 hDeriv hq hτ0 hτ ?_)
  filter_upwards [hρ] with δ hd
  obtain ⟨d, hcut⟩ := hd
  exact hcut.trans (contact_cut_change_variable lam q τ x a M δ d.tmax
    d.deriv d.nonneg d.image d.inj d.inverse)

#print axioms phase_from_contact_window

end SAQG.Release.Threshold
