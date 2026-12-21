import Causal.Section10PlanarEnergy
import Foundation.PlanarFourier

/-! §§10.4 Cartesian realization: actual full two-dimensional planar L²
transform, not an independent radial-frequency datum. The smooth
finite-energy form core is the domain of this statement. -/
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal
open SAQG.Foundation.LogPolar
open SAQG.Foundation.PlanarFourier
open SAQG.Foundation.FibreHilbert
open SAQG.Foundation.MarginalSpectrum
namespace SAQG.Causal.Section10
set_option autoImplicit false
noncomputable section

theorem original_planar_finite_forms_Fourier_slice_readback
    (ψ : ℝ × ℝ → ℂ) (C : ContDiff ℝ 1 ψ) (A : MemLp ψ 2 volume)
    (P : MemLp (fderiv ℝ ψ) 2 volume)
    (Q : MemLp (fun q => actualEndpointRadius q • ψ q) 2 volume) :
    planeFourier (A.toLp ψ) =ᵐ[cyl] sliceFourier (halfDensity ψ) := by
  have PC := halfDensity_measurable C.continuous.measurable
  have PL := halfDensity_L2 C.continuous.measurable A
  have H₀ : logPolarUnitary (A.toLp ψ) = PL.toLp (halfDensity ψ) := by
    apply Lp.ext
    filter_upwards [logPolar_rep (A.toLp ψ),chart_pullback_ae A.coeFn_toLp,
      PL.coeFn_toLp] with p hp hψ h2
    change logPolarLinear (A.toLp ψ) p = _
    rw [hp,h2]
    unfold halfDensity
    rw [hψ]
  have LI : ∀ᵐ φ ∂angles, Integrable (fun t => halfDensity ψ (t,φ)) := by
    filter_upwards [original_cartesian_finite_forms_give_analytic_slices ψ C P Q] with φ H
    exact integrable_of_physical_strip_moments _ (PC.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable H
  change cylinderFourier (logPolarUnitary (A.toLp ψ)) =ᵐ[cyl] _
  rw [H₀]
  exact cylinderFourier_L1_slices PC PL LI

private theorem original_planar_slice_continuous (ψ : ℝ × ℝ → ℂ)
    (C : Continuous ψ) (φ : ℝ) :
    Continuous (fun t => halfDensity ψ (t,φ)) :=
  (Complex.continuous_ofReal.comp Real.continuous_exp).mul
    ((C.comp chart_continuous).comp (continuous_id.prodMk continuous_const))

private theorem kill_planar_state_from_actual_zero_slices
    (ψ : ℝ × ℝ → ℂ) (C : Continuous ψ) (A : MemLp ψ 2 volume)
    (Z : ∀ᵐ φ ∂angles, (fun t => halfDensity ψ (t,φ)) = 0) : A.toLp ψ=0 := by
  have : SFinite angles := by unfold angles; infer_instance
  have H : MeasurableSet {p | halfDensity ψ p = 0} :=
    measurableSet_eq_fun (halfDensity_measurable C.measurable) measurable_const
  have S : ∀ᵐ p ∂cyl, halfDensity ψ p=0 := by
    change ∀ᵐ p ∂((volume : Measure ℝ).prod angles), halfDensity ψ p=0
    exact (Measure.ae_prod_iff_ae_ae H).2
      ((Measure.ae_ae_comm H).2 (Z.mono fun φ h =>
        Eventually.of_forall fun t => congrFun h t))
  have U : logPolarUnitary (A.toLp ψ) = 0 := by
    apply Lp.ext
    filter_upwards [logPolar_rep (A.toLp ψ),chart_pullback_ae A.coeFn_toLp,S,
      Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=cyl)] with p hp hψ h0 zz
    change logPolarLinear (A.toLp ψ) p = _
    rw [hp,zz,show halfDensity (⇑(A.toLp ψ)) p=halfDensity ψ p by simp only [halfDensity,hψ]]
    exact h0
  exact logPolarUnitary.injective (U.trans logPolarUnitary.map_zero.symm)

theorem original_actual_smooth_planar_positive_orientation_impossible
    (ψ : ℝ × ℝ → ℂ) (C : ContDiff ℝ 1 ψ) (A : MemLp ψ 2 volume)
    (P : MemLp (fderiv ℝ ψ) 2 volume)
    (Q : MemLp (fun q => actualEndpointRadius q • ψ q) 2 volume)
    (E : ∀ᵐ p ∂cyl, p.1<0 → planeFourier (A.toLp ψ) p=0) :
    A.toLp ψ = 0 := by
  have G := original_planar_finite_forms_Fourier_slice_readback ψ C A P Q
  have F := ae_radial_slices (E.and G)
  apply kill_planar_state_from_actual_zero_slices ψ C.continuous A
  filter_upwards [F,original_cartesian_finite_forms_give_analytic_slices ψ C P Q] with φ h M
  let g := fun t => halfDensity ψ (t,φ)
  have cg : Continuous g := original_planar_slice_continuous ψ C.continuous φ
  have H : ∀ᵐ x ∂(volume.restrict (Iio (0:ℝ))), (𝓕 g) x=0 := by
    rw [ae_restrict_iff' measurableSet_Iio]
    exact h.mono fun x e hx => e.2.symm.trans (e.1 hx)
  have cF : Continuous (𝓕 g) := by
    rw [show (𝓕 g) = _ from funext (actual_angular_wave_fourier_coordinates g)]
    exact (actual_physical_strip_real_continuous g cg.aestronglyMeasurable M).comp
      (continuous_const.mul continuous_id)
  have O := Measure.eqOn_open_of_ae_eq H isOpen_Iio cF.continuousOn continuous_const.continuousOn
  apply original_harmonic_window_forces_zero g cg M (-2) (-1) (by norm_num)
  intro k hk
  have k0 : k<0 := lt_trans hk.2 (by norm_num)
  have eq := O (show k/(2*Real.pi) ∈ Iio 0 from div_neg_of_neg_of_pos k0 (mul_pos (show (0:ℝ)<2 by norm_num) Real.pi_pos))
  rw [actual_angular_wave_fourier_coordinates] at eq
  have z : 2*Real.pi*(k/(2*Real.pi))=k := by field_simp [Real.pi_ne_zero]
  rw [z] at eq
  exact eq

theorem original_actual_smooth_planar_folded_boost_impossible
    (ψ χ : ℝ × ℝ → ℂ) (C : ContDiff ℝ 1 ψ) (D : ContDiff ℝ 1 χ)
    (A : MemLp ψ 2 volume) (B : MemLp χ 2 volume)
    (P : MemLp (fderiv ℝ ψ) 2 volume) (R : MemLp (fderiv ℝ χ) 2 volume)
    (Q : MemLp (fun q => actualEndpointRadius q • ψ q) 2 volume)
    (S : MemLp (fun q => actualEndpointRadius q • χ q) 2 volume)
    (β : ℝ) (b0 : β≠0)
    (E : ∀ᵐ p ∂cyl, planeFourier (B.toLp χ) p =
      unfoldedRadialPhase β ((|2*Real.pi*p.1|:ℝ):ℂ) • planeFourier (A.toLp ψ) p) :
    A.toLp ψ = 0 := by
  have G := original_planar_finite_forms_Fourier_slice_readback ψ C A P Q
  have H := original_planar_finite_forms_Fourier_slice_readback χ D B R S
  have F := ae_radial_slices (E.and (G.and H))
  apply kill_planar_state_from_actual_zero_slices ψ C.continuous A
  filter_upwards [F,original_cartesian_finite_forms_give_analytic_slices ψ C P Q,
    original_cartesian_finite_forms_give_analytic_slices χ D R S] with φ h M N
  let g := fun t => halfDensity ψ (t,φ)
  let k := fun t => halfDensity χ (t,φ)
  have cg : Continuous g := original_planar_slice_continuous ψ C.continuous φ
  have ck : Continuous k := original_planar_slice_continuous χ D.continuous φ
  have q : (fun x : ℝ => (𝓕 k) x) =ᵐ[volume] fun x =>
      unfoldedRadialPhase β ((|2*Real.pi*x|:ℝ):ℂ) • (𝓕 g) x :=
    h.mono fun x e => e.2.2.symm.trans (e.1.trans (congrArg (fun a => _ • a) e.2.1))
  have cf (f : ℝ→ℂ) (C₀ : Continuous f) (M₀ : PhysicalStripMoments f) : Continuous (𝓕 f) := by
    rw [show (𝓕 f) = _ from funext (actual_angular_wave_fourier_coordinates f)]
    exact (actual_physical_strip_real_continuous f C₀.aestronglyMeasurable M₀).comp
      (continuous_const.mul continuous_id)
  have cp : Continuous (fun x : ℝ => unfoldedRadialPhase β ((|2*Real.pi*x|:ℝ):ℂ)) := by
    unfold unfoldedRadialPhase
    fun_prop
  have eq := Measure.eq_of_ae_eq q (cf k ck N) (cp.smul (cf g cg M))
  apply original_folded_harmonic_boost_impossible g k cg ck M N β b0
  filter_upwards with w
  have z : 2*Real.pi*(w/(2*Real.pi))=w := by field_simp [Real.pi_ne_zero]
  have hg := congrFun eq (w/(2*Real.pi))
  rwa [actual_angular_wave_fourier_coordinates,actual_angular_wave_fourier_coordinates,z] at hg

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_planar_finite_forms_Fourier_slice_readback
#print axioms SAQG.Causal.Section10.original_actual_smooth_planar_positive_orientation_impossible
#print axioms SAQG.Causal.Section10.original_actual_smooth_planar_folded_boost_impossible
