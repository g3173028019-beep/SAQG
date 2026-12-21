import Dynamics.MixedPairResidue
import Mathlib.Analysis.Complex.RealDeriv

/-! The no-nonreal-zero assertion of dsp:free, on the actual matched
positive mixed measure. K is Herglotz, whereas K/z is anti-Herglotz.
Monotonicity on a true support gap allows at most one factor zero; it
does not exclude real zeros in higher gaps or establish a dispersion
integrability estimate. -/
noncomputable section
open Complex MeasureTheory Set Filter SAQG.Quantum
open scoped Topology MeasureTheory
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairCM (M : ℝ) : ℝ := M/(32*Real.pi^2)

theorem pairCM_pos (M : ℝ) (hM : 0 < M) : 0 < pairCM M := by unfold pairCM; positivity

private theorem plus_resolvent (z : ℂ) (t : ℝ) :
    resolvent (-z) t = ((t:ℂ)+z)⁻¹ := by
  unfold resolvent
  rw [Ring.inverse_eq_inv']
  change ((t:ℂ)- -z)⁻¹ = _
  rw [sub_neg_eq_add]

private theorem plus_ne_zero_of_support (P : PositiveShearMeasure) (z : ℂ)
    (hz : z ∈ pairComplexDomain P) (t : ℝ) (ht : t ∈ P.mu.support) :
    (t:ℂ)+z ≠ 0 := by
  intro h
  exact hz ⟨t,ht,eq_neg_of_add_eq_zero_left h⟩

private theorem plus_resolvent_integrable (P : PositiveShearMeasure) (z : ℂ)
    (hz : z ∈ pairComplexDomain P) : Integrable (fun t : ℝ => ((t:ℂ)+z)⁻¹) P.mu := by
  have := P.finite
  exact (integrable_resolvent (A:=ℂ) (μ:=P.mu) (show -z ∉ _ from hz)).congr
    (ae_of_all _ (plus_resolvent z))

private theorem plus_resolvent_sq_integrable (P : PositiveShearMeasure) (z : ℂ)
    (hz : z ∈ pairComplexDomain P) : Integrable (fun t : ℝ => ((t:ℂ)+z)⁻¹^2) P.mu := by
  have := P.finite
  let C := (Metric.infDist (-z) ((algebraMap ℝ ℂ) '' P.mu.support))⁻¹
  have hC : 0 ≤ C := inv_nonneg.2 Metric.infDist_nonneg
  have hm : Measurable (fun t : ℝ => ((t:ℂ)+z)⁻¹^2) := by fun_prop
  refine (integrable_const (C^2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.support_mem_ae (μ:=P.mu)] with t ht
  have H := norm_resolvent_le_inv_infDist_support (μ:=P.mu) (a:= -z) (show -z ∉ _ from hz) ht
  rw [plus_resolvent] at H
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) H 2

private theorem ratio_integrable (P : PositiveShearMeasure) (z : ℂ)
    (hz : z ∈ pairComplexDomain P) : Integrable (fun t : ℝ => (t:ℂ)/((t:ℂ)+z)) P.mu := by
  have := P.finite
  refine ((integrable_const (1:ℂ)).sub ((plus_resolvent_integrable P z hz).const_mul z)).congr ?_
  filter_upwards [Measure.support_mem_ae (μ:=P.mu)] with t ht
  change 1 - z*((t:ℂ)+z)⁻¹ = (t:ℂ)/((t:ℂ)+z)
  field_simp [plus_ne_zero_of_support P z hz t ht]
  ring

private theorem ratio_sq_integrable (P : PositiveShearMeasure) (z : ℂ)
    (hz : z ∈ pairComplexDomain P) : Integrable (fun t : ℝ => (t:ℂ)/((t:ℂ)+z)^2) P.mu := by
  refine ((plus_resolvent_integrable P z hz).sub
    ((plus_resolvent_sq_integrable P z hz).const_mul z)).congr ?_
  filter_upwards [Measure.support_mem_ae (μ:=P.mu)] with t ht
  change ((t:ℂ)+z)⁻¹-z*((t:ℂ)+z)⁻¹^2 = (t:ℂ)/((t:ℂ)+z)^2
  field_simp [plus_ne_zero_of_support P z hz t ht]
  ring

theorem pairComplexFactor_integral (P : PositiveShearMeasure) (M : ℝ) (z : ℂ)
    (hz : z ∈ pairComplexDomain P) :
    pairComplexFactor P M z = (pairCM M : ℂ)*(∫ t : ℝ, (t:ℂ)/((t:ℂ)+z) ∂P.mu) := by
  have := P.finite
  unfold pairComplexFactor pairCM
  congr 1
  rw [resolventTransform_apply]
  calc
    _ = ∫ t : ℝ, 1-z*((t:ℂ)+z)⁻¹ ∂P.mu := by
      rw [integral_sub (integrable_const _) ((plus_resolvent_integrable P z hz).const_mul z),
        integral_const_mul,integral_const,Complex.real_smul,mul_one]
      refine congrArg (fun v : ℂ => (P.mu.real univ:ℝ)-z*v) ?_
      exact integral_congr_ae (ae_of_all _ (plus_resolvent z))
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [Measure.support_mem_ae (μ:=P.mu)] with t ht
      field_simp [plus_ne_zero_of_support P z hz t ht]
      ring

private theorem spectral_integral_pos (P : PositiveShearMeasure) (hm : P.mu ≠ 0)
    (f : ℝ → ℝ) (hI : Integrable f P.mu) (hp : ∀ᵐ t ∂P.mu, 0 < f t) :
    0 < ∫ t, f t ∂P.mu := by
  have hS : Function.support f =ᵐ[P.mu] univ := by
    filter_upwards [hp] with t ht
    simp [Function.mem_support,ht.ne']
  rw [integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h => h.le)) hI,measure_congr hS]
  exact Measure.measure_univ_pos.2 hm

private theorem ratio_im (z : ℂ) (t : ℝ) :
    ((t:ℂ)/((t:ℂ)+z)).im = -(z.im)*t/Complex.normSq ((t:ℂ)+z) := by
  rw [div_eq_mul_inv,Complex.mul_im,Complex.inv_im]
  simp only [Complex.ofReal_im,Complex.ofReal_re,Complex.add_im,zero_add,zero_mul,add_zero]
  ring

private theorem responseRatio_im (z : ℂ) (t : ℝ) (hn : (t:ℂ)+z ≠ 0) :
    (z*((t:ℂ)/((t:ℂ)+z))).im = z.im*t^2/Complex.normSq ((t:ℂ)+z) := by
  have he : z*((t:ℂ)/((t:ℂ)+z)) = (t:ℂ)-((t:ℂ)^2)/((t:ℂ)+z) := by
    field_simp
    ring
  rw [he,Complex.sub_im,Complex.ofReal_im,div_eq_mul_inv,Complex.mul_im,Complex.inv_im,
    ← Complex.ofReal_pow]
  simp only [Complex.ofReal_im,Complex.ofReal_re,Complex.add_im,zero_add,zero_mul,add_zero]
  ring

/-- The normalized K/z has the anti-Herglotz orientation. -/
theorem pair_factor_strict_im (P : PositiveShearMeasure) (M : ℝ) (hM : 0 < M)
    (hm : P.mu ≠ 0) (z : ℂ) (hz : z.im ≠ 0) :
    (pairComplexFactor P M z).im*z.im < 0 := by
  let g := fun t : ℝ => (t:ℂ)/((t:ℂ)+z)
  have hzD := pairComplexDomain_of_im_ne_zero P z hz
  have hI : Integrable g P.mu := ratio_integrable P z hzD
  have hi := Complex.imCLM.integrable_comp hI
  have hInt : Integrable (fun t => -z.im*(g t).im) P.mu := hi.const_mul _
  have hPos := spectral_integral_pos P hm _ hInt (by
    filter_upwards [P.gap,Measure.support_mem_ae (μ:=P.mu)] with t ht hS
    unfold g
    rw [ratio_im, ← mul_div_assoc]
    have ht': 0 < t := P.gap_pos.trans_le ht
    have hZ := Complex.normSq_pos.2 (plus_ne_zero_of_support P z hzD t hS)
    have H : 0 < (-z.im)*(-z.im*t) := by rw [← mul_assoc]; exact mul_pos (mul_self_pos.2 (neg_ne_zero.2 hz)) ht'
    exact div_pos H hZ)
  rw [integral_const_mul] at hPos
  have hIm := Complex.imCLM.integral_comp_comm hI
  simp only [Complex.imCLM_apply] at hIm
  rw [pairComplexFactor_integral P M z hzD,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,← hIm]
  have hNeg : (∫ t, (g t).im ∂P.mu)*z.im < 0 := by linarith
  nlinarith [mul_neg_of_pos_of_neg (pairCM_pos M hM) hNeg]

/-- The physical K itself has positive imaginary part in the upper half
plane and negative imaginary part in the lower half plane. -/
theorem pair_K_strict_im (P : PositiveShearMeasure) (M : ℝ) (hM : 0 < M)
    (hm : P.mu ≠ 0) (z : ℂ) (hz : z.im ≠ 0) :
    0 < (pairResponseComplex P M z).im*z.im := by
  let g := fun t : ℝ => z*((t:ℂ)/((t:ℂ)+z))
  have hzD := pairComplexDomain_of_im_ne_zero P z hz
  have hi : Integrable g P.mu := (ratio_integrable P z hzD).const_mul _
  have hJ := Complex.imCLM.integrable_comp hi
  have hInt : Integrable (fun t => z.im*(g t).im) P.mu := hJ.const_mul _
  have hPos := spectral_integral_pos P hm _ hInt (by
    filter_upwards [P.gap,Measure.support_mem_ae (μ:=P.mu)] with t ht hS
    unfold g
    have hZ := plus_ne_zero_of_support P z hzD t hS
    rw [responseRatio_im z t hZ, ← mul_div_assoc,← mul_assoc]
    exact div_pos (mul_pos (mul_self_pos.2 hz) (sq_pos_of_pos (P.gap_pos.trans_le ht)))
      (Complex.normSq_pos.2 hZ))
  rw [integral_const_mul] at hPos
  have hIm := Complex.imCLM.integral_comp_comm hi
  simp only [Complex.imCLM_apply] at hIm
  have he : pairResponseComplex P M z = (pairCM M : ℂ) * (∫ t, g t ∂P.mu) := by
    unfold pairResponseComplex pairCM g
    rw [integral_const_mul]
    ring
  rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,← hIm]
  have H := mul_pos (pairCM_pos M hM) hPos
  simpa only [mul_assoc,mul_comm,mul_left_comm] using H

private theorem realRatio_integrable (P : PositiveShearMeasure) (x : ℝ)
    (hx : (x:ℂ) ∈ pairComplexDomain P) : Integrable (fun t : ℝ => t/(t+x)) P.mu := by
  have H := Complex.reCLM.integrable_comp (ratio_integrable P (x:ℂ) hx)
  refine H.congr (ae_of_all _ (fun t => ?_))
  change ((t:ℂ)/((t:ℂ)+(x:ℂ))).re = _
  rw [← Complex.ofReal_add,← Complex.ofReal_div,Complex.ofReal_re]

/-- No factor zero anywhere in the true basal gap, not only in
the conservative interval specified by the input lower bound. -/
theorem pair_factor_real_pos_below_support (P : PositiveShearMeasure) (M : ℝ) (hM : 0 < M)
    (hm : P.mu ≠ 0) (x : ℝ) (hx : ∀ t ∈ P.mu.support, -x < t) :
    0 < (pairComplexFactor P M (x:ℂ)).re := by
  have hxD : (x:ℂ) ∈ pairComplexDomain P := by
    rintro ⟨t,ht,he⟩
    have HH := congrArg Complex.re he
    change t = -x at HH
    exact (hx t ht).ne' HH
  have hI := realRatio_integrable P x hxD
  have hp := spectral_integral_pos P hm _ hI (by
    filter_upwards [P.gap, Measure.support_mem_ae (μ:=P.mu)] with t ht hS
    exact div_pos (P.gap_pos.trans_le ht) (by linarith [hx t hS]))
  have hfun : (fun t : ℝ => (t:ℂ)/((t:ℂ)+(x:ℂ))) = fun t => ((t/(t+x):ℝ):ℂ) := by
    funext t
    push_cast
    rfl
  rw [pairComplexFactor_integral P M _ hxD,hfun,integral_complex_ofReal,← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_pos (pairCM_pos M hM) hp

theorem pair_factor_real_pos (P : PositiveShearMeasure) (M : ℝ) (hM : 0 < M)
    (hm : P.mu ≠ 0) (x : ℝ) (hx : -P.minGap < x) :
    0 < (pairComplexFactor P M (x:ℂ)).re := by
  apply pair_factor_real_pos_below_support P M hM hm x
  intro t ht
  have hS := Measure.support_subset_of_isClosed (μ:=P.mu) isClosed_Ici P.gap ht
  change P.minGap ≤ t at hS
  linarith

theorem pair_inverse_analyticAt_below_support (P : PositiveShearMeasure) (M : ℝ) (hM : 0 < M)
    (hm : P.mu ≠ 0) (x : ℝ) (h₀ : x ≠ 0)
    (hx : ∀ t ∈ P.mu.support, -x < t) :
    AnalyticAt ℂ (fun z => (pairResponseComplex P M z)⁻¹) (x:ℂ) := by
  have hxD : (x:ℂ) ∈ pairComplexDomain P := by
    rintro ⟨t,ht,he⟩
    have HH := congrArg Complex.re he
    change t = -x at HH
    exact (hx t ht).ne' HH
  have hK : pairResponseComplex P M (x:ℂ) ≠ 0 := by
    rw [pairComplexFactor_decompose P M _ hxD]
    refine mul_ne_zero (by exact_mod_cast h₀) ?_
    intro he
    have H := pair_factor_real_pos_below_support P M hM hm x hx
    rw [he,Complex.zero_re] at H
    exact lt_irrefl _ H
  exact ((pairResponseComplex_analytic P M).analyticAt
    ((pairComplexDomain_open P).mem_nhds hxD)).inv hK

theorem pairResponse_nonzero_nonreal (P : PositiveShearMeasure) (M : ℝ) (hM : 0 < M)
    (hm : P.mu ≠ 0) (z : ℂ) (hz : z.im ≠ 0) : pairResponseComplex P M z ≠ 0 := by
  have H := pair_K_strict_im P M hM hm z hz
  intro he
  rw [he,Complex.zero_im,zero_mul] at H
  exact lt_irrefl _ H

theorem pairResponse_nonzero_basal_gap (P : PositiveShearMeasure) (M : ℝ) (hM : 0 < M)
    (hm : P.mu ≠ 0) (x : ℝ) (hx : -P.minGap < x) (h₀ : x ≠ 0) :
    pairResponseComplex P M (x:ℂ) ≠ 0 := by
  rw [pairComplexFactor_decompose P M _ (pairComplexDomain_of_gap P (x:ℂ) hx)]
  refine mul_ne_zero (by exact_mod_cast h₀) ?_
  intro h
  have H := pair_factor_real_pos P M hM hm x hx
  rw [h,Complex.zero_re] at H
  exact lt_irrefl _ H

theorem pair_inverse_analytic_away_real_and_basal_gap (P : PositiveShearMeasure) (M : ℝ)
    (hM : 0 < M) (hm : P.mu ≠ 0) :
    AnalyticOn ℂ (fun z => (pairResponseComplex P M z)⁻¹)
      {z : ℂ | z.im ≠ 0 ∨ (-P.minGap < z.re ∧ z ≠ 0)} := by
  apply AnalyticOn.inv
  · apply (pairResponseComplex_analytic P M).mono
    intro z hz
    rcases hz with h | ⟨h,_⟩
    · exact pairComplexDomain_of_im_ne_zero P z h
    · exact pairComplexDomain_of_gap P z h
  · intro z hz
    rcases hz with h | ⟨h,h₀⟩
    · exact pairResponse_nonzero_nonreal P M hM hm z h
    · by_cases hi : z.im ≠ 0
      · exact pairResponse_nonzero_nonreal P M hM hm z hi
      · have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [not_ne_iff.mp hi]
        rw [← he]
        apply pairResponse_nonzero_basal_gap P M hM hm z.re h
        intro hh
        exact h₀ (by rw [← he,hh,Complex.ofReal_zero])

/-- Positive mass for the actual nonempty physical exposure, from the
same static integral and zero-momentum calibration. -/
theorem physical_mixed_mass_nonzero (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    (mixedExposureShearMeasure S x a b δ hx hd hg).mu ≠ 0 := by
  have H := physical_pair_static_positive S x a b δ hx ha hb hd hg
  rw [pair_zero_static S.dynamics x a b δ hx ha.le hb.le hd (S.dynamics_gap δ hg)] at H
  have hJ : 0 < guideWorkJ S.dynamics x a b := by
    unfold guideWorkJ
    exact div_pos (pos_of_mul_pos_right H Real.pi_pos.le) (by positivity)
  have hμ := mixed_exposure_mass_eq_guide S x a b δ hx ha.le hb.le hd hg
  intro h
  have hz : 8*Real.pi*guideWorkJ S.dynamics x a b = 0 := by
    simpa [h,Measure.real_def] using hμ.symm
  exact (mul_pos (by positivity : 0 < 8*Real.pi) hJ).ne' hz

theorem actual_pair_inverse_analytic (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    AnalyticOn ℂ (fun z =>
      (pairResponseComplex (mixedExposureShearMeasure S x a b δ hx hd hg) M z)⁻¹)
      {z : ℂ | z.im ≠ 0 ∨ (-(4*δ) < z.re ∧ z ≠ 0)} :=
  pair_inverse_analytic_away_real_and_basal_gap _ M hM
    (physical_mixed_mass_nonzero S x a b δ hx ha hb hd hg)

private theorem ratio_sq_integral_resolvents (P : PositiveShearMeasure) (z : ℂ)
    (hz : z ∈ pairComplexDomain P) :
    (∫ t : ℝ, (t:ℂ)/((t:ℂ)+z)^2 ∂P.mu) =
      resolventTransform P.mu (-z) - z*(∫ t : ℝ, (resolvent (-z) t)^2 ∂P.mu) := by
  calc
    _ = ∫ t : ℝ, ((t:ℂ)+z)⁻¹-z*((t:ℂ)+z)⁻¹^2 ∂P.mu := by
      apply integral_congr_ae
      filter_upwards [Measure.support_mem_ae (μ:=P.mu)] with t ht
      field_simp [plus_ne_zero_of_support P z hz t ht]
      ring
    _ = _ := by
      rw [integral_sub (plus_resolvent_integrable P z hz) ((plus_resolvent_sq_integrable P z hz).const_mul z),
        integral_const_mul,resolventTransform_apply]
      simp_rw [plus_resolvent]

theorem pairComplexFactor_hasDeriv (P : PositiveShearMeasure) (M : ℝ) (z : ℂ)
    (hz : z ∈ pairComplexDomain P) :
    HasDerivAt (pairComplexFactor P M)
      (-(pairCM M:ℂ)*(∫ t : ℝ, (t:ℂ)/((t:ℂ)+z)^2 ∂P.mu)) z := by
  have := P.finite
  have hR := hasDerivAt_resolventTransform (μ:=P.mu) (-z) (show -z ∉ _ from hz)
  have hC := hR.comp z (hasDerivAt_id z).neg
  have H := ((hasDerivAt_const z (P.mu.real univ:ℂ)).sub ((hasDerivAt_id z).mul hC)).const_mul
    (pairCM M:ℂ)
  convert H using 1
  · rfl
  · simp only [Function.comp_apply,id_eq]
    rw [ratio_sq_integral_resolvents P z hz]
    ring

def pairRealFactor (P : PositiveShearMeasure) (M x : ℝ) : ℝ :=
  (pairComplexFactor P M (x:ℂ)).re

theorem pairRealFactor_hasDeriv (P : PositiveShearMeasure) (M x : ℝ)
    (hx : (x:ℂ) ∈ pairComplexDomain P) :
    HasDerivAt (pairRealFactor P M)
      (-(pairCM M)*(∫ t : ℝ, t/(t+x)^2 ∂P.mu)) x := by
  have H := (pairComplexFactor_hasDeriv P M (x:ℂ) hx).real_of_complex
  have he : (fun t : ℝ => (t:ℂ)/((t:ℂ)+(x:ℂ))^2) = fun t => ((t/(t+x)^2:ℝ):ℂ) := by
    funext t
    push_cast
    rfl
  rw [he,integral_complex_ofReal,← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_re] at H
  exact H

theorem pairRealFactor_deriv_neg (P : PositiveShearMeasure) (M x : ℝ) (hM : 0 < M)
    (hm : P.mu ≠ 0) (hx : (x:ℂ) ∈ pairComplexDomain P) :
    deriv (pairRealFactor P M) x < 0 := by
  rw [(pairRealFactor_hasDeriv P M x hx).deriv]
  have HI : Integrable (fun t : ℝ => t/(t+x)^2) P.mu := by
    refine (Complex.reCLM.integrable_comp (ratio_sq_integrable P (x:ℂ) hx)).congr (ae_of_all _ ?_)
    intro t
    change ((t:ℂ)/((t:ℂ)+(x:ℂ))^2).re = _
    rw [← Complex.ofReal_add,← Complex.ofReal_pow,← Complex.ofReal_div,Complex.ofReal_re]
  have hPos := spectral_integral_pos P hm _ HI (by
    filter_upwards [P.gap,Measure.support_mem_ae (μ:=P.mu)] with t ht hS
    have H : t+x ≠ 0 := fun hn => plus_ne_zero_of_support P (x:ℂ) hx t hS (by exact_mod_cast hn)
    exact div_pos (P.gap_pos.trans_le ht) (sq_pos_of_ne_zero H))
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (pairCM_pos M hM)) hPos

/-- Strict slope on every convex interval disjoint from the reflected
true support, including any interior gap at higher energies. -/
theorem pairRealFactor_strictAntiOn_gap (P : PositiveShearMeasure) (M : ℝ) (hM : 0 < M)
    (hm : P.mu ≠ 0) (G : Set ℝ) (hg : Convex ℝ G)
    (hD : ∀ x ∈ G, (x:ℂ) ∈ pairComplexDomain P) :
    StrictAntiOn (pairRealFactor P M) G := by
  apply strictAntiOn_of_deriv_neg hg
  · intro x hx
    exact (pairRealFactor_hasDeriv P M x (hD x hx)).continuousAt.continuousWithinAt
  · intro x hx
    exact pairRealFactor_deriv_neg P M x hM hm (hD x (interior_subset hx))

theorem pair_extra_gap_zero_unique (P : PositiveShearMeasure) (M : ℝ) (hM : 0 < M)
    (hm : P.mu ≠ 0) (G : Set ℝ) (hg : Convex ℝ G)
    (hD : ∀ x ∈ G, (x:ℂ) ∈ pairComplexDomain P)
    (x y : ℝ) (hx : x ∈ G) (hy : y ∈ G) (hx₀ : x ≠ 0) (hy₀ : y ≠ 0)
    (hKx : pairResponseComplex P M (x:ℂ) = 0) (hKy : pairResponseComplex P M (y:ℂ) = 0) :
    x = y := by
  have hxC : (x:ℂ) ≠ 0 := by exact_mod_cast hx₀
  have hyC : (y:ℂ) ≠ 0 := by exact_mod_cast hy₀
  rw [pairComplexFactor_decompose P M _ (hD x hx),mul_eq_zero] at hKx
  rw [pairComplexFactor_decompose P M _ (hD y hy),mul_eq_zero] at hKy
  exact (pairRealFactor_strictAntiOn_gap P M hM hm G hg hD).injOn hx hy
    (by simp [pairRealFactor,hKx.resolve_left hxC,hKy.resolve_left hyC])

/-- If an extra zero exists in a higher negative real support gap,
it is simple and K's complex derivative there is real and positive.
No existence claim for such a zero is made. -/
theorem pair_extra_negative_gap_simple_zero (P : PositiveShearMeasure) (M x : ℝ)
    (hM : 0 < M) (hm : P.mu ≠ 0) (hx : (x:ℂ) ∈ pairComplexDomain P) (hx₀ : x < 0)
    (hK : pairResponseComplex P M (x:ℂ) = 0) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (pairResponseComplex P M) (d:ℂ) (x:ℂ) := by
  let R := ∫ t : ℝ, t/(t+x)^2 ∂P.mu
  have hFx : pairComplexFactor P M (x:ℂ) = 0 := by
    rw [pairComplexFactor_decompose P M _ hx,mul_eq_zero] at hK
    exact hK.resolve_left (by exact_mod_cast hx₀.ne)
  have hF := pairComplexFactor_hasDeriv P M (x:ℂ) hx
  have hE : (fun t : ℝ => (t:ℂ)/((t:ℂ)+(x:ℂ))^2) =
      fun t => ((t/(t+x)^2:ℝ):ℂ) := by
    funext t
    push_cast
    rfl
  rw [hE,integral_complex_ofReal,← Complex.ofReal_neg,← Complex.ofReal_mul] at hF
  have hn := pairRealFactor_deriv_neg P M x hM hm hx
  rw [(pairRealFactor_hasDeriv P M x hx).deriv] at hn
  have hP := (hasDerivAt_id (x:ℂ)).mul hF
  have hNear : pairResponseComplex P M =ᶠ[𝓝 (x:ℂ)] (fun z => id z * pairComplexFactor P M z) := by
    filter_upwards [(pairComplexDomain_open P).mem_nhds hx] with z hz
    exact pairComplexFactor_decompose P M z hz
  have H := hP.congr_of_eventuallyEq hNear
  refine ⟨x*(-pairCM M*R),mul_pos_of_neg_of_neg hx₀ hn,?_⟩
  simpa only [id_eq,hFx,mul_zero,zero_add,add_zero,← Complex.ofReal_mul] using H

#print axioms pair_factor_strict_im
#print axioms pair_K_strict_im
#print axioms actual_pair_inverse_analytic
#print axioms pairRealFactor_deriv_neg
#print axioms pair_extra_gap_zero_unique
#print axioms pair_extra_negative_gap_simple_zero
end SAQG.Full.Dynamics
