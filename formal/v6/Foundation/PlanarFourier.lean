import Foundation.FibreHilbert
import Foundation.MarginalSpectrum

/-! Partial Fourier transform on the full cylinder Hilbert space.
The transform is applied in the radial coordinate but is an onto
complex-linear isometry with the angular variable still present. -/
set_option autoImplicit false
namespace SAQG.Foundation.PlanarFourier
open MeasureTheory Filter Set
open scoped ENNReal FourierTransform
open AreaHilbert LogPolar MarginalSpectrum FibreHilbert FourierSpectrum

local instance : SFinite angles := by unfold angles; infer_instance

noncomputable def liftIsometry (T : LogL2 ≃ₗᵢ[ℂ] LogL2) : Fibres →ₗᵢ[ℂ] Fibres where
  toLinearMap := T.toContinuousLinearEquiv.toContinuousLinearMap.compLpₗ 2 angles
  norm_map' f := ContinuousLinearMap.norm_compLp_of_isometry
    (L := T.toContinuousLinearEquiv.toContinuousLinearMap) T.isometry f

theorem liftIsometry_coe (T : LogL2 ≃ₗᵢ[ℂ] LogL2) (f : Fibres) :
    liftIsometry T f =ᵐ[angles] fun θ => T (f θ) :=
  T.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp' f

theorem liftIsometry_surj (T : LogL2 ≃ₗᵢ[ℂ] LogL2) :
    Function.Surjective (liftIsometry T) := by
  intro g
  refine ⟨liftIsometry T.symm g,?_⟩
  apply Lp.ext
  filter_upwards [liftIsometry_coe T (liftIsometry T.symm g),liftIsometry_coe T.symm g] with θ ht hs
  rw [ht,hs,T.apply_symm_apply]

noncomputable def liftFibre (T : LogL2 ≃ₗᵢ[ℂ] LogL2) : Fibres ≃ₗᵢ[ℂ] Fibres :=
  LinearIsometryEquiv.ofSurjective (liftIsometry T) (liftIsometry_surj T)

noncomputable def cylinderFourier : CylinderL2 ≃ₗᵢ[ℂ] CylinderL2 :=
  fibreUnitary.trans ((liftFibre (Lp.fourierTransformₗᵢ ℝ ℂ)).trans fibreUnitary.symm)

noncomputable def planeFourier : PlanarL2 ≃ₗᵢ[ℂ] CylinderL2 :=
  logPolarUnitary.trans cylinderFourier

theorem cylinderFourier_on_fibres (f : CylinderL2) :
    ∀ᵐ θ ∂angles, curry (cylinderFourier f) θ = Lp.fourierTransformₗᵢ ℝ ℂ (curry f θ) := by
  have h : fibreUnitary (cylinderFourier f) = liftIsometry (Lp.fourierTransformₗᵢ ℝ ℂ) (fibreUnitary f) := by
    change fibreUnitary (fibreUnitary.symm (liftIsometry (Lp.fourierTransformₗᵢ ℝ ℂ) (fibreUnitary f))) = _
    exact fibreUnitary.apply_symm_apply _
  change ∀ᵐ θ ∂angles, fibreUnitary (cylinderFourier f) θ =
    Lp.fourierTransformₗᵢ ℝ ℂ (fibreUnitary f θ)
  rw [h]
  exact liftIsometry_coe _ _

theorem cylinderFourier_L1_slices {f : ℝ×ℝ → ℂ}
    (hf : Measurable f) (hf₂ : MemLp f 2 cyl)
    (h₁ : ∀ᵐ θ ∂angles, Integrable (fun u => f (u,θ))) :
    cylinderFourier (hf₂.toLp f) =ᵐ[cyl] sliceFourier f := by
  let F : CylinderL2 := hf₂.toLp f
  let G := cylinderFourier F
  have hθ : ∀ᵐ θ ∂angles, ∀ᵐ u ∂(volume : Measure ℝ), G (u,θ) = sliceFourier f (u,θ) := by
    filter_upwards [h₁,curry_ae_radial F,curry_ae_radial G,cylinderFourier_on_fibres F,
      ae_radial_slices hf₂.coeFn_toLp] with θ hi hF hG hC hra
    have he : curry F θ =ᵐ[volume] fun u => f (u,θ) := hF.trans hra
    have hp := fourier_L1_L2_ae (curry F θ) (hi.congr he.symm)
    rw [hC] at hG
    exact hG.symm.trans (hp.trans (Eventually.of_forall (fun u =>
      Real.fourier_congr_ae he u)))
  have hM : MeasurableSet {p : ℝ×ℝ | G p = sliceFourier f p} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable G).measurable (sliceFourier_measurable hf)
  change ∀ᵐ p ∂((volume : Measure ℝ).prod angles), G p = sliceFourier f p
  exact (Measure.ae_prod_iff_ae_ae hM).2 ((Measure.ae_ae_comm hM).2 hθ)

end SAQG.Foundation.PlanarFourier
