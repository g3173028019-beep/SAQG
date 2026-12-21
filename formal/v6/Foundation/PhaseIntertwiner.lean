import Foundation.PlanarFourier
import Foundation.MultiplierOperator

/-! The finite physical dilation on the full angular-fibre Hilbert
space acts as the radial Fourier phase, without restricting to one
Gaussian, one angle, or one cyclic subspace. -/
set_option autoImplicit false
namespace SAQG.Foundation.PhaseIntertwiner
open MeasureTheory Filter Set
open scoped ENNReal FourierTransform SchwartzMap
open AreaHilbert LogPolar MarginalSpectrum AngularFourier FourierSpectrum
open FibreHilbert PlanarFourier MultiplierOperator

local instance : SFinite angles := by unfold angles; infer_instance

noncomputable def phase (t ω : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*(t*ω) : ℝ) : ℂ)*Complex.I)

theorem phase_continuous (t : ℝ) : Continuous (phase t) := by
  unfold phase
  fun_prop

theorem phase_norm (t ω : ℝ) : ‖phase t ω‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

noncomputable def phaseMul (t : ℝ) : LogL2 →L[ℂ] LogL2 :=
  boundedMul (phase_continuous t).measurable (fun ω => (phase_norm t ω).le)

theorem phaseMul_coe (t : ℝ) (f : LogL2) : phaseMul t f =ᵐ[volume] fun ω => phase t ω*f ω :=
  boundedMul_coe (phase_continuous t).measurable _ f

theorem shift_fourier_L1 (t : ℝ) (f : LogL2) (hf : Integrable (f : ℝ → ℂ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (logShift t f) =
      phaseMul t (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  let T := Lp.fourierTransformₗᵢ ℝ ℂ
  apply Lp.ext
  filter_upwards [fourier_L1_L2_ae (logShift t f) (shifted_L1 f hf t),
    fourier_L1_L2_ae f hf, phaseMul_coe t (T f)] with ω ha hb hc
  change T (logShift t f) ω = phaseMul t (T f) ω
  rw [ha,hc,hb]
  have he : (logShift t f : ℝ → ℂ) =ᵐ[volume] fun u => f (u+t) :=
    Lp.coeFn_compMeasurePreserving f (shift_measure_preserving t)
  rw [Real.fourier_congr_ae he, rightShift_fourier]
  rfl

theorem shift_fourier_all (t : ℝ) (f : LogL2) :
    Lp.fourierTransformₗᵢ ℝ ℂ (logShift t f) =
      phaseMul t (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  let T := Lp.fourierTransformₗᵢ ℝ ℂ
  let S : Set LogL2 := {f | T (logShift t f) = phaseMul t (T f)}
  have hs : IsClosed S := isClosed_eq (T.continuous.comp (logShift t).continuous)
    ((phaseMul t).continuous.comp T.continuous)
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM (by simp)
  exact hd.induction_on f hs (fun g => by
    have hi : Integrable ((SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ) g : LogL2) : ℝ → ℂ) :=
      (g.integrable (μ := (volume : Measure ℝ))).congr
        (g.coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) (volume : Measure ℝ)).symm
    exact shift_fourier_L1 t _ hi)

noncomputable def cylinderShift (t : ℝ) : CylinderL2 →ₗᵢ[ℂ] CylinderL2 :=
  Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (E := ℂ) (p := 2)
    (fun p : ℝ×ℝ => (p.1+t,p.2)) (shift_cyl_preserving t)

theorem cylinderShift_coe (t : ℝ) (f : CylinderL2) :
    cylinderShift t f =ᵐ[cyl] fun p => f (p.1+t,p.2) :=
  Lp.coeFn_compMeasurePreserving f (shift_cyl_preserving t)

theorem cylinderShift_zero (f : CylinderL2) : cylinderShift 0 f = f := by
  apply Lp.ext
  filter_upwards [cylinderShift_coe 0 f] with p hp
  simpa only [add_zero,Prod.mk.eta] using hp

theorem cylinderShift_add (t s : ℝ) (f : CylinderL2) :
    cylinderShift t (cylinderShift s f) = cylinderShift (t+s) f := by
  apply Lp.ext
  have hh := (shift_cyl_preserving t).quasiMeasurePreserving.ae_eq_comp (cylinderShift_coe s f)
  filter_upwards [cylinderShift_coe t (cylinderShift s f),hh,cylinderShift_coe (t+s) f]
    with p ht hs hts
  rw [ht]
  rw [hts]
  rw [← add_assoc]
  exact hs

theorem shift_on_radial_fibres (t : ℝ) (f : CylinderL2) :
    ∀ᵐ θ ∂angles, curry (cylinderShift t f) θ = logShift t (curry f θ) := by
  filter_upwards [curry_ae_radial (cylinderShift t f),curry_ae_radial f,
    ae_radial_slices (cylinderShift_coe t f)] with θ hG hF hS
  apply Lp.ext
  have ht := (shift_measure_preserving t).quasiMeasurePreserving.ae_eq_comp hF
  filter_upwards [hG,hS,ht,Lp.coeFn_compMeasurePreserving (curry f θ)
    (shift_measure_preserving t)] with u hg hs hf hd
  exact hg.trans (hs.trans (hf.symm.trans hd.symm))

noncomputable def cylPhaseMul (t : ℝ) : CylinderL2 →L[ℂ] CylinderL2 :=
  boundedMul ((phase_continuous t).measurable.comp measurable_fst)
    (fun p : ℝ×ℝ => (phase_norm t p.1).le)

theorem cylPhaseMul_coe (t : ℝ) (f : CylinderL2) :
    cylPhaseMul t f =ᵐ[cyl] fun p => phase t p.1 * f p :=
  boundedMul_coe ((phase_continuous t).measurable.comp measurable_fst) _ f

theorem phaseMul_on_radial_fibres (t : ℝ) (f : CylinderL2) :
    ∀ᵐ θ ∂angles, curry (cylPhaseMul t f) θ = phaseMul t (curry f θ) := by
  filter_upwards [curry_ae_radial (cylPhaseMul t f),curry_ae_radial f,
    ae_radial_slices (cylPhaseMul_coe t f)] with θ hG hF hS
  apply Lp.ext
  filter_upwards [hG,hF,hS,phaseMul_coe t (curry f θ)] with u hg hf hs ht
  exact hg.trans (hs.trans (congrArg (phase t u * ·) hf.symm |>.trans ht.symm))

theorem cylinderShift_fourier (t : ℝ) (f : CylinderL2) :
    cylinderFourier (cylinderShift t f) = cylPhaseMul t (cylinderFourier f) := by
  apply fibreUnitary.injective
  apply Lp.ext
  let T := Lp.fourierTransformₗᵢ ℝ ℂ
  filter_upwards [cylinderFourier_on_fibres (cylinderShift t f),cylinderFourier_on_fibres f,
    phaseMul_on_radial_fibres t (cylinderFourier f),shift_on_radial_fibres t f] with θ hG hF hP hS
  change curry (cylinderFourier (cylinderShift t f)) θ =
    curry (cylPhaseMul t (cylinderFourier f)) θ
  rw [hG,hP,hF,hS]
  exact shift_fourier_all t _

noncomputable def planarShift (t : ℝ) (f : PlanarL2) : PlanarL2 :=
  logPolarUnitary.symm (cylinderShift t (logPolarUnitary f))

theorem planarShift_zero (f : PlanarL2) : planarShift 0 f = f := by
  unfold planarShift
  rw [cylinderShift_zero,logPolarUnitary.symm_apply_apply]

theorem planarShift_add (t s : ℝ) (f : PlanarL2) :
    planarShift t (planarShift s f) = planarShift (t+s) f := by
  unfold planarShift
  rw [logPolarUnitary.apply_symm_apply,cylinderShift_add]

theorem planarShift_fourier (t : ℝ) (f : PlanarL2) :
    planeFourier (planarShift t f) = cylPhaseMul t (planeFourier f) := by
  change cylinderFourier (logPolarUnitary (logPolarUnitary.symm (cylinderShift t (logPolarUnitary f)))) =
    cylPhaseMul t (cylinderFourier (logPolarUnitary f))
  rw [logPolarUnitary.apply_symm_apply]
  exact cylinderShift_fourier t _

theorem planarShift_actual (t : ℝ) (f : PlanarL2) :
    planarShift t f =ᵐ[volume] planarDil t f := by
  let g := planarShift t f
  let fC := logPolarUnitary f
  have hg : logPolarUnitary g = cylinderShift t fC := logPolarUnitary.apply_symm_apply _
  have hF := (shift_cyl_preserving t).quasiMeasurePreserving.ae_eq_comp (logPolar_rep f)
  have hG := logPolar_rep g
  change (logPolarUnitary g : CylinderL2) =ᵐ[cyl] halfDensity g at hG
  rw [hg] at hG
  have hc : (fun p => g (chart p)) =ᵐ[cyl] fun p => planarDil t f (chart p) := by
    filter_upwards [hG,cylinderShift_coe t fC,hF] with p hga hsb hfc
    change fC (p.1+t,p.2) = halfDensity f (p.1+t,p.2) at hfc
    have he := hga.symm.trans (hsb.trans hfc)
    rw [← halfDensity_intertwines] at he
    unfold halfDensity at he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) he
  have hp : ∀ᵐ p ∂cyl, jacobianDensity p ≠ 0 := Eventually.of_forall (fun p =>
    (ENNReal.ofReal_pos.2 (sq_pos_of_pos (Real.exp_pos p.1))).ne')
  have he := (withDensity_ae_eq jacobianDensity_measurable.aemeasurable hp).2 hc
  have hDm : Measurable (planarDil t f) := by
    unfold planarDil
    exact measurable_const.mul ((Lp.stronglyMeasurable f).measurable.comp
      ((measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)))
  have hmap : (g : ℝ×ℝ → ℂ) =ᵐ[Measure.map chart (cyl.withDensity jacobianDensity)] planarDil t f :=
    (ae_map_iff chart_continuous.measurable.aemeasurable
      (measurableSet_eq_fun (Lp.stronglyMeasurable g).measurable hDm)).2 he
  rw [chart_measure_preserving.map_eq] at hmap
  exact hmap

end SAQG.Foundation.PhaseIntertwiner
