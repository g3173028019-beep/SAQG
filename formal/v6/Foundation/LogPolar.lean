import Foundation.GaussianContact
import Foundation.AreaHilbert
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Planar dilation in log-polar coordinates
The native planar measure is dC₁ dC₂. The chart is (u,θ)↦
(exp u cos θ,exp u sin θ), θ∈(-π,π). The factors exp(2u) in the
measure and exp(u) in the half-density are distinct.
-/

set_option autoImplicit false
namespace SAQG.Foundation.LogPolar
open MeasureTheory Set Filter
open scoped ENNReal
open GaussianContact

noncomputable def chart (p : ℝ × ℝ) : ℝ × ℝ :=
  polarCoord.symm (Real.exp p.1,p.2)

noncomputable def angles : Measure ℝ := volume.restrict (Ioo (-Real.pi) Real.pi)
noncomputable def cyl : Measure (ℝ × ℝ) := volume.prod angles

theorem chart_continuous : Continuous chart := by
  unfold chart
  fun_prop

theorem lintegral_exp_jacobian (G : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0:ℝ), G r) = ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp u)*G (Real.exp u) := by
  rw [← Real.range_exp, ← image_univ]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  simp [abs_of_pos (Real.exp_pos _)]

/-- Two exact Jacobians r dr and dr=eᵘ du. -/
theorem lintegral_chart (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ C : ℝ × ℝ, F C) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((Real.exp p.1)^2)*F (chart p) ∂cyl := by
  have hpolar := lintegral_comp_polarCoord_symm F
  let G : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1*F (polarCoord.symm p)
  have hG : Measurable G := by
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hF.comp continuous_polarCoord_symm.measurable)
  have hc : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((Real.exp p.1)^2)*F (chart p)) := by
    apply Measurable.mul
    · exact ENNReal.measurable_ofReal.comp
        ((Real.continuous_exp.comp continuous_fst).pow 2).measurable
    · exact hF.comp chart_continuous.measurable
  have : SFinite angles := by unfold angles; infer_instance
  unfold cyl
  rw [lintegral_prod _ hc.aemeasurable]
  rw [← hpolar]
  change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, G p ∂((volume : Measure ℝ).prod volume)) = _
  rw [setLIntegral_prod G hG.aemeasurable, lintegral_exp_jacobian]
  apply lintegral_congr
  intro u
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro θ
  change ENNReal.ofReal (Real.exp u)*(ENNReal.ofReal (Real.exp u)*F (chart (u,θ))) =
    ENNReal.ofReal ((Real.exp u)^2)*F (chart (u,θ))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, pow_two]

/-- The Hilbert half-density chart on representatives. -/
noncomputable def halfDensity (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (Real.exp p.1 : ℂ)*f (chart p)

theorem halfDensity_measurable {f : ℝ × ℝ → ℂ} (hf : Measurable f) :
    Measurable (halfDensity f) :=
  (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).measurable.mul
    (hf.comp chart_continuous.measurable)

theorem halfDensity_norm_integral {f : ℝ × ℝ → ℂ} (hf : Measurable f) :
    (∫⁻ C : ℝ × ℝ, ENNReal.ofReal (‖f C‖^2)) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖halfDensity f p‖^2) ∂cyl := by
  have hm : Measurable fun C : ℝ × ℝ => ENNReal.ofReal (‖f C‖^2) := ENNReal.measurable_ofReal.comp (hf.norm.pow_const 2)
  rw [lintegral_chart _ hm]
  apply lintegral_congr
  intro p
  unfold halfDensity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _)]

theorem halfDensity_L2 {f : ℝ × ℝ → ℂ} (hf : Measurable f) (h : MemLp f 2 volume) :
    MemLp (halfDensity f) 2 cyl := by
  have hfi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 h
  have hnonneg (p : ℝ × ℝ) : 0 ≤ ‖halfDensity f p‖^2 := sq_nonneg _
  have hnorm := halfDensity_norm_integral hf
  have hm := (halfDensity_measurable hf).norm.pow_const 2
  refine (memLp_two_iff_integrable_sq_norm (halfDensity_measurable hf).aestronglyMeasurable).2 ?_
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnonneg), ← hnorm]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun p : ℝ × ℝ => sq_nonneg ‖f p‖))).1 hfi.2

/-- Exact intertwining at finite t. The planar Jacobian amplitude
exp t becomes ordinary translation of the radial logarithm. -/
theorem chart_shift (t : ℝ) (p : ℝ × ℝ) :
    chart (p.1+t,p.2) = (Real.exp t*(chart p).1,Real.exp t*(chart p).2) := by
  unfold chart
  simp [polarCoord,Real.exp_add]
  constructor <;> ring

noncomputable def planarDil (t : ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (Real.exp t : ℂ) * f (Real.exp t*p.1, Real.exp t*p.2)

theorem halfDensity_intertwines (f : ℝ × ℝ → ℂ) (t : ℝ) (p : ℝ × ℝ) :
    halfDensity (planarDil t f) p = halfDensity f (p.1+t,p.2) := by
  unfold halfDensity planarDil
  rw [chart_shift, Real.exp_add, Complex.ofReal_mul, mul_assoc]


noncomputable def jacobianDensity (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.exp p.1)^2)

theorem jacobianDensity_measurable : Measurable jacobianDensity :=
  ENNReal.measurable_ofReal.comp (((Real.continuous_exp.comp continuous_fst).pow 2).measurable)

theorem chart_measure_preserving :
    MeasurePreserving chart (cyl.withDensity jacobianDensity) volume := by
  refine ⟨chart_continuous.measurable, ?_⟩
  ext s hs
  have h :=
    lintegral_chart (s.indicator (fun _ => (1:ℝ≥0∞))) (measurable_const.indicator hs)
  rw [lintegral_indicator hs, lintegral_const, one_mul, Measure.restrict_apply_univ] at h
  rw [Measure.map_apply chart_continuous.measurable hs,withDensity_apply _ (chart_continuous.measurable hs),
    h, ← lintegral_indicator (chart_continuous.measurable hs)]
  apply lintegral_congr
  intro p
  by_cases hp : chart p ∈ s <;> simp [jacobianDensity,hp]

theorem chart_pullback_ae {f g : (ℝ × ℝ) → ℂ} (h : f =ᵐ[volume] g) :
    (fun p => f (chart p)) =ᵐ[cyl] fun p => g (chart p) := by
  have h' := chart_measure_preserving.quasiMeasurePreserving.ae_eq_comp h
  have hp : ∀ᵐ p ∂cyl, jacobianDensity p ≠ 0 := Eventually.of_forall fun p =>
    (ENNReal.ofReal_pos.2 (sq_pos_of_pos (Real.exp_pos p.1))).ne'
  exact (withDensity_ae_eq jacobianDensity_measurable.aemeasurable hp).1 h'

noncomputable abbrev PlanarL2 := Lp ℂ 2 (volume : Measure (ℝ × ℝ))
noncomputable abbrev CylinderL2 := Lp ℂ 2 cyl

theorem toLp_halfDensity_spec (f : PlanarL2) :
    ((halfDensity_L2 (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).toLp (halfDensity f) :
      CylinderL2) =ᵐ[cyl] halfDensity f :=
  (halfDensity_L2 (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).coeFn_toLp

noncomputable def logPolarLinear : PlanarL2 →ₗ[ℂ] CylinderL2 where
  toFun f := (halfDensity_L2 (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).toLp (halfDensity f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [toLp_halfDensity_spec (f+g), toLp_halfDensity_spec f,
      toLp_halfDensity_spec g, chart_pullback_ae (Lp.coeFn_add f g),
      Lp.coeFn_add ((halfDensity_L2 (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).toLp _)
      ((halfDensity_L2 (Lp.stronglyMeasurable g).measurable (Lp.memLp g)).toLp _)] with p h hx hy hc hab
    rw [h,hab]
    change halfDensity (⇑(f+g)) p = _ + _
    rw [hx,hy]
    unfold halfDensity
    rw [hc]
    simp [mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [toLp_halfDensity_spec (c • f), toLp_halfDensity_spec f,
      chart_pullback_ae (Lp.coeFn_smul c f),
      Lp.coeFn_smul c ((halfDensity_L2 (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).toLp _)] with p h hx hc hab
    rw [h]
    simp only [RingHom.id_apply]
    rw [hab]
    change halfDensity (⇑(c • f)) p = c * _
    rw [hx]
    unfold halfDensity
    rw [hc]
    change _ * (c*_) = _
    ring

theorem logPolar_rep (f : PlanarL2) : logPolarLinear f =ᵐ[cyl] halfDensity f :=
  toLp_halfDensity_spec f

theorem lp_norm_sq_lintegral {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) : ‖f‖^2 = (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ).toReal := by
  have h := MeasureTheory.L2.integral_inner_eq_sq_eLpNorm (𝕜 := ℂ) f
  rw [← MeasureTheory.L2.inner_def, inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  rw [h]
  congr 1
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  norm_cast

noncomputable def logPolarIsometry : PlanarL2 →ₗᵢ[ℂ] CylinderL2 where
  toLinearMap := logPolarLinear
  norm_map' f := by
    have h := halfDensity_norm_integral (Lp.stronglyMeasurable f).measurable
    have hc : (∫⁻ p, ENNReal.ofReal (‖logPolarLinear f p‖^2) ∂cyl) =
        ∫⁻ p, ENNReal.ofReal (‖halfDensity f p‖^2) ∂cyl := by
      apply lintegral_congr_ae
      exact (logPolar_rep f).mono (fun p hp => congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖^2)) hp)
    have he : ‖logPolarLinear f‖^2 = ‖f‖^2 := by
      rw [lp_norm_sq_lintegral, lp_norm_sq_lintegral, hc, h]
    nlinarith [norm_nonneg (logPolarLinear f), norm_nonneg f]

theorem angles_ae : ∀ᵐ p : ℝ × ℝ ∂cyl, p.2 ∈ Ioo (-Real.pi) Real.pi := by
  have : SFinite angles := by unfold angles; infer_instance
  exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := angles)).tendsto_ae
    (ae_restrict_mem measurableSet_Ioo)

noncomputable def inverseChart (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.log (polarCoord p).1, (polarCoord p).2)

theorem inverseChart_measurable : Measurable inverseChart := by
  unfold inverseChart
  have hfirst : Continuous (fun p : ℝ × ℝ => (polarCoord p).1) := by
    change Continuous (fun p : ℝ × ℝ => Real.sqrt (p.1^2+p.2^2))
    fun_prop
  have hsecond : Measurable (fun p : ℝ × ℝ => (polarCoord p).2) :=
    Complex.measurable_arg.comp Complex.equivRealProdCLM.symm.continuous.measurable
  exact (Real.measurable_log.comp hfirst.measurable).prodMk hsecond

theorem chart_left_inverse_ae : inverseChart ∘ chart =ᵐ[cyl] id := by
  filter_upwards [angles_ae] with p hp
  have hmem : (Real.exp p.1,p.2) ∈ polarCoord.target := ⟨Real.exp_pos _,hp⟩
  have hc := polarCoord.right_inv hmem
  change (Real.log (polarCoord (chart p)).1, (polarCoord (chart p)).2) = p
  unfold chart
  rw [hc,Real.log_exp]

/-- The inverse has the reciprocal radial half-density; it belongs
to planar L² for every cylinder L² vector, not just Gaussian tests. -/
noncomputable def inverseRepresentative (g : CylinderL2) (p : ℝ × ℝ) : ℂ :=
  ((Real.exp (inverseChart p).1 : ℂ))⁻¹ * g (inverseChart p)

theorem inverseRepresentative_mem (g : CylinderL2) :
    MemLp (inverseRepresentative g) 2 volume := by
  have hm : Measurable (inverseRepresentative g) := by
    unfold inverseRepresentative
    exact ((Complex.continuous_ofReal.comp Real.continuous_exp).measurable.comp
        (measurable_fst.comp inverseChart_measurable)).inv.mul
      ((Lp.stronglyMeasurable g).measurable.comp inverseChart_measurable)
  have hi : (halfDensity (inverseRepresentative g)) =ᵐ[cyl] g := by
    filter_upwards [chart_left_inverse_ae] with p hp
    change inverseChart (chart p) = p at hp
    unfold halfDensity inverseRepresentative
    rw [hp,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos p.1).ne'),one_mul]
  have he : (∫⁻ p, ENNReal.ofReal (‖halfDensity (inverseRepresentative g) p‖^2) ∂cyl) =
      ∫⁻ p, ENNReal.ofReal (‖g p‖^2) ∂cyl := by
    apply lintegral_congr_ae
    exact hi.mono (fun p hp => congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖^2)) hp)
  have hG := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)).2
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun p => sq_nonneg ‖inverseRepresentative g p‖)),
    halfDensity_norm_integral hm, he]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun p => sq_nonneg ‖g p‖))).1 hG

theorem logPolar_surjective : Function.Surjective logPolarIsometry := by
  intro g
  let f := (inverseRepresentative_mem g).toLp (inverseRepresentative g)
  refine ⟨f, Lp.ext ?_⟩
  filter_upwards [logPolar_rep f, chart_pullback_ae (inverseRepresentative_mem g).coeFn_toLp,
    chart_left_inverse_ae] with p hh hf hp
  change inverseChart (chart p) = p at hp
  change logPolarLinear f p = g p
  rw [hh]
  unfold halfDensity
  rw [hf]
  unfold inverseRepresentative
  rw [hp,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos p.1).ne'),one_mul]

noncomputable def logPolarUnitary : PlanarL2 ≃ₗᵢ[ℂ] CylinderL2 :=
  LinearIsometryEquiv.ofSurjective logPolarIsometry logPolar_surjective

end SAQG.Foundation.LogPolar
