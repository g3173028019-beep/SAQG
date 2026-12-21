import Foundation.FourierSpectrum
import Foundation.LaplaceResolvent

/-! Angular marginals of squared Fourier amplitudes, not a chosen
effective spectral density. All spectral Fubini rearrangements are
dominated by that squared amplitude. Frequencies here are cycles. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace SAQG.Foundation.MarginalSpectrum
open MeasureTheory Filter Set
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap
open AreaHilbert LogPolar AngularFourier FourierSpectrum

noncomputable def sliceFourier (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  𝓕 (fun u => f (u,p.2)) p.1

theorem sliceFourier_measurable {f : ℝ × ℝ → ℂ} (hf : Measurable f) :
    Measurable (sliceFourier f) := by
  let k : (ℝ × ℝ) × ℝ → ℂ := fun q =>
    Complex.exp ((-2*Real.pi*(q.2*q.1.1) : ℝ)*Complex.I)*f (q.2,q.1.2)
  have hk : Measurable k := by
    apply Measurable.mul
    · apply Complex.continuous_exp.measurable.comp
      have h : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          ((-2*Real.pi*(q.2*q.1.1) : ℝ) : ℂ)*Complex.I) := by fun_prop
      exact h.measurable
    · exact hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have he : sliceFourier f = fun p => ∫ u : ℝ, k (p,u) := by
    funext p
    rw [sliceFourier,Real.fourier_eq']
    apply integral_congr_ae
    exact Eventually.of_forall (fun u => by
      unfold k
      simp [smul_eq_mul,mul_comm u])
  rw [he]
  exact hk.stronglyMeasurable.integral_prod_right'.measurable

theorem scalar_cosine_identity_fun {g : ℝ → ℂ} (hg : Integrable g) (hg₂ : MemLp g 2 volume) (t : ℝ) :
    (∫ u : ℝ, (star (g u)*g (u+t)).re) =
      ∫ ω : ℝ, ‖𝓕 g ω‖^2 * Real.cos (2*Real.pi*t*ω) := by
  let f : LogL2 := hg₂.toLp g
  have he : f =ᵐ[volume] g := hg₂.coeFn_toLp
  have hf := hg.congr he.symm
  have ht := (shift_measure_preserving t).quasiMeasurePreserving.ae_eq_comp he
  calc
    _ = ∫ u : ℝ, (star (f u)*f (u+t)).re := by
      apply integral_congr_ae
      filter_upwards [he,ht] with u hu hv
      change f (u+t) = g (u+t) at hv
      rw [hu,hv]
    _ = ∫ ω : ℝ, ‖𝓕 (f : ℝ → ℂ) ω‖^2 * Real.cos (2*Real.pi*t*ω) :=
      scalar_cosine_identity f hf t
    _ = _ := integral_congr_ae (Eventually.of_forall (fun ω =>
      congrArg (fun z : ℂ => ‖z‖^2 * Real.cos (2*Real.pi*t*ω)) (Real.fourier_congr_ae he ω)))

theorem slice_energy_preserved {g : ℝ → ℂ} (hg : Integrable g) (hg₂ : MemLp g 2 volume) :
    Integrable (fun ω => ‖𝓕 g ω‖^2) ∧
      (∫ ω, ‖𝓕 g ω‖^2) = ∫ u, ‖g u‖^2 := by
  let f : LogL2 := hg₂.toLp g
  have he : f =ᵐ[volume] g := hg₂.coeFn_toLp
  have hf := hg.congr he.symm
  let T := Lp.fourierTransformₗᵢ ℝ ℂ
  have hF : T f =ᵐ[volume] 𝓕 g :=
    (fourier_L1_L2_ae f hf).trans (Eventually.of_forall
      (fun ω => Real.fourier_congr_ae he ω))
  have hE := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (T f))).1 (Lp.memLp _)
  refine ⟨hE.congr (hF.mono (fun _ hh => congrArg (fun z : ℂ => ‖z‖^2) hh)), ?_⟩
  have h0 := (scalar_cosine_identity_fun hg hg₂ 0).symm
  simp only [mul_zero,zero_mul,Real.cos_zero,mul_one,add_zero] at h0
  rw [h0]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    change (star (g u)*g u).re = ‖g u‖^2
    rw [show star (g u)*g u = ((‖g u‖^2 : ℝ) : ℂ) by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl]
    rfl)

theorem sliceFourier_sq_integrable {f : ℝ × ℝ → ℂ} (hf : Measurable f)
    (h₁ : ∀ θ, Integrable (fun u => f (u,θ))) (h₂ : MemLp f 2 cyl) :
    Integrable (fun p => ‖sliceFourier f p‖^2) cyl := by
  have : SFinite angles := by unfold angles; infer_instance
  have hs : Integrable (fun p => ‖f p‖^2) cyl :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 h₂
  have hsE : ∀ᵐ θ ∂angles, Integrable (fun u => ‖f (u,θ)‖^2) volume := hs.prod_left_ae
  have hae : ∀ᵐ θ ∂angles, Integrable (fun ω => ‖sliceFourier f (ω,θ)‖^2) ∧
      (∫ ω, ‖sliceFourier f (ω,θ)‖^2) = ∫ u, ‖f (u,θ)‖^2 := by
    filter_upwards [hsE] with θ hθ
    let g : ℝ → ℂ := fun u => f (u,θ)
    have hm : Measurable g := hf.comp (measurable_id.prodMk measurable_const)
    have hg : MemLp g 2 (volume : Measure ℝ) :=
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hθ
    exact slice_energy_preserved (g := g) (h₁ θ) hg
  exact (integrable_prod_iff' ((sliceFourier_measurable hf).norm.pow_const 2).aestronglyMeasurable).2
    ⟨hae.mono (fun _ h => h.1), (hs.integral_prod_right).congr (hae.mono (fun θ h => by
      change (∫ ω, ‖f (ω,θ)‖^2) = ∫ ω, ‖‖sliceFourier f (ω,θ)‖^2‖
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h.2.symm))⟩

noncomputable def density (f : ℝ × ℝ → ℂ) (ω : ℝ) : ℝ :=
  ∫ θ, ‖sliceFourier f (ω,θ)‖^2 ∂angles

theorem density_integrable {f : ℝ × ℝ → ℂ} (hf : Measurable f)
    (h₁ : ∀ θ, Integrable (fun u => f (u,θ))) (h₂ : MemLp f 2 cyl) :
    Integrable (density f) := by
  have : SFinite angles := by unfold angles; infer_instance
  have H : Integrable (fun p : ℝ × ℝ => ‖sliceFourier f p‖^2)
    ((volume : Measure ℝ).prod angles) := sliceFourier_sq_integrable hf h₁ h₂
  unfold density
  exact H.integral_prod_left

theorem density_nonnegative (f : ℝ × ℝ → ℂ) (ω : ℝ) : 0 ≤ density f ω :=
  integral_nonneg (fun _ => sq_nonneg _)


theorem shift_cyl_preserving (t : ℝ) :
    MeasurePreserving (fun p : ℝ×ℝ => (p.1+t,p.2)) cyl cyl := by
  have : SFinite angles := by unfold angles; infer_instance
  exact (shift_measure_preserving t).skew_product
    (g := fun (_ : ℝ) (θ : ℝ) => θ) measurable_snd
    (Eventually.of_forall (fun _ => Measure.map_id))

theorem cylinder_correlation_cosine
    {f : ℝ × ℝ → ℂ} (hf : Measurable f)
    (h₁ : ∀ θ, Integrable (fun u => f (u,θ))) (h₂ : MemLp f 2 cyl) (t : ℝ) :
    (∫ p, (star (f p) * f (p.1+t,p.2)).re ∂cyl) =
      ∫ ω : ℝ, density f ω * Real.cos (2*Real.pi*t*ω) := by
  have : SFinite angles := by unfold angles; infer_instance
  let A : ℝ×ℝ → ℝ := fun p => (star (f p) * f (p.1+t,p.2)).re
  let B : ℝ×ℝ → ℝ := fun p => ‖sliceFourier f p‖^2 * Real.cos (2*Real.pi*t*p.1)
  have hiA : Integrable A cyl := by
    have hg := h₂.comp_measurePreserving (shift_cyl_preserving t)
    have hh : MemLp (fun p : ℝ×ℝ => star (f p)) 2 cyl := by
      refine h₂.congr_norm ((continuous_star.measurable.comp hf).aestronglyMeasurable) ?_
      exact Eventually.of_forall (fun _ => by simp)
    have hp : MemLp (fun p : ℝ×ℝ => star (f p) * f (p.1+t,p.2)) 1 cyl := hh.fun_mul hg
    exact (memLp_one_iff_integrable.1 hp).re
  have hiB : Integrable B cyl := by
    refine (sliceFourier_sq_integrable hf h₁ h₂).mono' ?_ ?_
    · have hc : Continuous (fun p : ℝ×ℝ => Real.cos (2*Real.pi*t*p.1)) := by fun_prop
      exact (((sliceFourier_measurable hf).norm.pow_const 2).mul hc.measurable).aestronglyMeasurable
    · exact Eventually.of_forall (fun p => by
        unfold B
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _))
  have hf₂ := ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 h₂).prod_left_ae
  unfold cyl at hiA hiB
  calc
    _ = ∫ θ, ∫ u, A (u,θ) ∂volume ∂angles := integral_prod_symm _ hiA
    _ = ∫ θ, ∫ u, B (u,θ) ∂volume ∂angles := by
      apply integral_congr_ae
      filter_upwards [hf₂] with θ hθ
      exact scalar_cosine_identity_fun (h₁ θ)
        ((memLp_two_iff_integrable_sq_norm
          (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).2 hθ) t
    _ = ∫ ω, ∫ θ, B (ω,θ) ∂angles ∂volume := (integral_prod_symm _ hiB).symm.trans (integral_prod _ hiB)
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun ω => by simp [B,density,integral_mul_const])

open GaussianContact

set_option backward.isDefEq.respectTransparency false in
theorem complexGaussian_memLp {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) :
    MemLp (fun p => (packet a₁ a₂ w p : ℂ)) 2 volume := by
  have hc : Continuous (packet a₁ a₂ w) := by unfold packet; fun_prop
  refine (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp hc).aestronglyMeasurable).2 ?_
  let q := (Real.sqrt (2*Real.pi*w^2))⁻¹
  let b := 1/(2*w^2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hI (a : ℝ) : Integrable (fun x : ℝ => Real.exp (-b*(x-a)^2)) (volume : Measure ℝ) := by
    let F : ℝ → ℝ := fun x => Real.exp (-b*x^2)
    let T : ℝ → ℝ := fun x => x-a
    have hT : MeasurePreserving T (volume : Measure ℝ) volume := by
      simpa only [T,sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-a)
    have hF : Integrable F (volume : Measure ℝ) := integrable_exp_neg_mul_sq hb
    change Integrable (F ∘ T) (volume : Measure ℝ)
    exact MeasurePreserving.integrable_comp_of_integrable (f := T) (g := F) hT hF
  have hJ : Integrable (fun p : ℝ × ℝ => q^2 * (Real.exp (-b*(p.1-a₁)^2) *
      Real.exp (-b*(p.2-a₂)^2))) ((volume : Measure ℝ).prod volume) :=
    ((hI a₁).mul_prod (hI a₂)).const_mul (q^2)
  refine hJ.congr (Eventually.of_forall (fun p => ?_))
  change q^2 * (Real.exp (-b*(p.1-a₁)^2)*Real.exp (-b*(p.2-a₂)^2)) =
    ‖(packet a₁ a₂ w p : ℂ)‖^2
  rw [Complex.norm_real,Real.norm_of_nonneg (by unfold packet; positivity),packet,mul_pow,
    ← Real.exp_nat_mul, ← Real.exp_add]
  change q^2 * Real.exp (-b*(p.1-a₁)^2 + -b*(p.2-a₂)^2) =
    q^2 * Real.exp (2*(-((p.1-a₁)^2+(p.2-a₂)^2)/(4*w^2)))
  congr 2
  dsimp [b]
  ring

noncomputable def gaussianChart (a₁ a₂ w : ℝ) : ℝ×ℝ → ℂ :=
  halfDensity (fun p => (packet a₁ a₂ w p : ℂ))

theorem gaussianChart_measurable (a₁ a₂ w : ℝ) : Measurable (gaussianChart a₁ a₂ w) := by
  apply halfDensity_measurable
  have hc : Continuous (packet a₁ a₂ w) := by unfold packet; fun_prop
  exact Complex.continuous_ofReal.measurable.comp hc.measurable

theorem gaussianChart_L2 {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) :
    MemLp (gaussianChart a₁ a₂ w) 2 cyl := by
  apply halfDensity_L2 _ (complexGaussian_memLp hw a₁ a₂)
  have hc : Continuous (packet a₁ a₂ w) := by unfold packet; fun_prop
  exact Complex.continuous_ofReal.measurable.comp hc.measurable

theorem gaussianCorrelation_chart (a₁ a₂ w t : ℝ) :
    correlation a₁ a₂ w t =
      ∫ p, (star (gaussianChart a₁ a₂ w p) * gaussianChart a₁ a₂ w (p.1+t,p.2)).re ∂cyl := by
  have hp : Continuous (packet a₁ a₂ w) := by unfold packet; fun_prop
  have hdl : Continuous (dilated t (packet a₁ a₂ w)) := by
    unfold dilated
    exact continuous_const.mul (hp.comp ((continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul continuous_snd)))
  have hm : Measurable (fun C => packet a₁ a₂ w C * dilated t (packet a₁ a₂ w) C) :=
    (hp.mul hdl).measurable
  have hpp (p : ℝ × ℝ) : 0 ≤ packet a₁ a₂ w p := by unfold packet; positivity
  have hnp (p : ℝ × ℝ) : 0 ≤ packet a₁ a₂ w p * dilated t (packet a₁ a₂ w) p := by
    unfold dilated
    exact mul_nonneg (hpp _) (mul_nonneg (Real.exp_pos _).le (hpp _))
  have he (p : ℝ×ℝ) :
      (star (gaussianChart a₁ a₂ w p)*gaussianChart a₁ a₂ w (p.1+t,p.2)).re =
        (Real.exp p.1)^2 * (packet a₁ a₂ w (chart p) * dilated t (packet a₁ a₂ w) (chart p)) := by
    unfold gaussianChart
    rw [← halfDensity_intertwines]
    unfold planarDil halfDensity dilated
    simp only [← Complex.ofReal_mul, RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_re]
    ring
  unfold correlation
  simp_rw [he]
  have hme : Measurable (fun C => ENNReal.ofReal (packet a₁ a₂ w C * dilated t (packet a₁ a₂ w) C)) :=
    ENNReal.measurable_ofReal.comp hm
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnp) hm.aestronglyMeasurable,
    lintegral_chart _ hme]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun p =>
    mul_nonneg (sq_nonneg _) (hnp (chart p)))) ?_]
  · congr 1
    apply lintegral_congr
    exact fun p => (ENNReal.ofReal_mul (sq_nonneg (Real.exp p.1))).symm
  · exact ((((Real.continuous_exp.comp continuous_fst).pow 2).measurable).mul
      (hm.comp chart_continuous.measurable)).aestronglyMeasurable

/-- Actual angular marginal D of the prepared Gaussian, at all physical
slips and in cycles frequency. It is a computed transform of the
physical packet, not an externally specified spectral law. -/
theorem physical_marginal_prepared {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) :
    Integrable (density (gaussianChart a₁ a₂ w)) ∧
      (∀ ω, 0 ≤ density (gaussianChart a₁ a₂ w) ω) ∧
      ∀ t, correlation a₁ a₂ w t =
        ∫ ω : ℝ, density (gaussianChart a₁ a₂ w) ω * Real.cos (2*Real.pi*t*ω) := by
  have hm := gaussianChart_measurable a₁ a₂ w
  have hi := gaussianChart_L2 hw a₁ a₂
  have h1 := gaussian_radial_L1 hw a₁ a₂
  refine ⟨density_integrable hm h1 hi, density_nonnegative _, ?_⟩
  intro t
  rw [gaussianCorrelation_chart]
  exact cylinder_correlation_cosine hm h1 hi t

end SAQG.Foundation.MarginalSpectrum
