import Causal.Section10ClosedCartesianDomain

/-! Original §10.4 orientation and folded-boost obstruction on the
whole actual closed Cartesian form, without smoothness of the limit.
The tests consume the source's physical preparation assumption and
literal frequency-side phase at the same Hilbert Fourier readback. -/
open MeasureTheory Filter Set
open scoped ENNReal FourierTransform Topology
open SAQG.Foundation.LogPolar SAQG.Foundation.FibreHilbert
open SAQG.Foundation.PlanarFourier SAQG.Foundation.FourierSpectrum
namespace SAQG.Causal.Section10
set_option autoImplicit false
noncomputable section

theorem original_closed_ray_measured_Fourier_readback (G : CylinderL2)
    (F : ActualCylinderRayAnalytic G) :
    ∀ᵐ φ ∂angles, ∃ K : ℝ→ℂ, Continuous K ∧
      curry G φ =ᵐ[volume] K ∧ PhysicalStripMoments K ∧
      (fun x => cylinderFourier G (x,φ)) =ᵐ[volume] (𝓕 K) := by
  filter_upwards [F,cylinderFourier_on_fibres G,curry_ae_radial (cylinderFourier G)] with φ H EQ E
  obtain ⟨K,KC,HK,KM⟩ := H
  have I : Integrable (curry G φ : ℝ→ℂ) :=
    (integrable_of_physical_strip_moments K KC.aestronglyMeasurable KM).congr HK.symm
  have T := fourier_L1_L2_ae (curry G φ) I
  rw [EQ] at E
  exact ⟨K,KC,HK,KM,E.symm.trans (T.trans (Eventually.of_forall fun x => Real.fourier_congr_ae HK x))⟩

private theorem actual_ray_Fourier_continuous {K : ℝ→ℂ} (KC : Continuous K)
    (KM : PhysicalStripMoments K) : Continuous (𝓕 K) := by
  rw [show (𝓕 K) = _ from funext (actual_angular_wave_fourier_coordinates K)]
  exact (actual_physical_strip_real_continuous K KC.aestronglyMeasurable KM).comp
    (continuous_const.mul continuous_id)

private theorem no_strict_negative_frequency_zero {K : ℝ→ℂ} (KC : Continuous K)
    (KM : PhysicalStripMoments K)
    (H : (𝓕 K) =ᵐ[volume.restrict (Iio (0:ℝ))] 0) : K=0 := by
  have O := Measure.eqOn_open_of_ae_eq H isOpen_Iio
    (actual_ray_Fourier_continuous KC KM).continuousOn continuous_const.continuousOn
  apply original_harmonic_window_forces_zero K KC KM (-2) (-1) (by norm_num)
  intro k hk
  have k0 : k<0 := lt_trans hk.2 (by norm_num)
  have e := O (show k/(2*Real.pi) ∈ Iio 0 from
    div_neg_of_neg_of_pos k0 (mul_pos (show (0:ℝ)<2 by norm_num) Real.pi_pos))
  rw [actual_angular_wave_fourier_coordinates] at e
  have z : 2*Real.pi*(k/(2*Real.pi))=k := by field_simp [Real.pi_ne_zero]
  rwa [z] at e

private theorem actual_cartesian_zero_from_zero_angular_fibres (ψ : PlanarL2)
    (Q : ∀ᵐ φ ∂angles, curry (logPolarUnitary ψ) φ=0) : ψ=0 := by
  apply logPolarUnitary.injective
  rw [logPolarUnitary.map_zero]
  apply fibreUnitary.injective
  rw [fibreUnitary.map_zero]
  apply Lp.ext
  filter_upwards [Q,Lp.coeFn_zero (E:=RayState) (p:=2) (μ:=angles)] with φ X Z
  exact X.trans Z.symm

theorem original_entire_finite_harmonic_form_rejects_sharp_orientation
    (ψ : PlanarL2) (F : ActualCartesianEndpointClosedForm ψ)
    (E : ∀ᵐ p ∂cyl, p.1<0 → planeFourier ψ p=0) : ψ=0 := by
  have A := original_closed_ray_measured_Fourier_readback (logPolarUnitary ψ)
    (original_entire_cartesian_closed_form_has_analytic_radial_slices ψ F)
  have S := ae_radial_slices E
  apply actual_cartesian_zero_from_zero_angular_fibres ψ
  filter_upwards [A,S] with φ H P
  obtain ⟨K,KC,HK,KM,T⟩ := H
  have NZ : (𝓕 K) =ᵐ[volume.restrict (Iio (0:ℝ))] 0 := by
    change ∀ᵐ x ∂volume.restrict (Iio (0:ℝ)), (𝓕 K) x = 0
    rw [ae_restrict_iff' measurableSet_Iio]
    filter_upwards [P,T] with x Z Q hx
    exact Q.symm.trans (Z hx)
  have z := no_strict_negative_frequency_zero KC KM NZ
  rw [z] at HK
  apply Lp.ext
  exact HK.trans (Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=volume)).symm

theorem original_entire_finite_harmonic_form_rejects_folded_boost
    (ψ χ : PlanarL2) (F : ActualCartesianEndpointClosedForm ψ)
    (X : ActualCartesianEndpointClosedForm χ) (β : ℝ) (hb : β≠0)
    (E : ∀ᵐ p ∂cyl, planeFourier χ p =
      unfoldedRadialPhase β ((|2*Real.pi*p.1|:ℝ):ℂ) • planeFourier ψ p) :
    ψ=0 := by
  have A := original_closed_ray_measured_Fourier_readback (logPolarUnitary ψ)
    (original_entire_cartesian_closed_form_has_analytic_radial_slices ψ F)
  have B := original_closed_ray_measured_Fourier_readback (logPolarUnitary χ)
    (original_entire_cartesian_closed_form_has_analytic_radial_slices χ X)
  apply actual_cartesian_zero_from_zero_angular_fibres ψ
  filter_upwards [A,B,ae_radial_slices E] with φ Fψ Fχ U
  obtain ⟨K,KC,HK,KM,T⟩ := Fψ
  obtain ⟨J,JC,_,JM,V⟩ := Fχ
  have Q : (fun x : ℝ => (𝓕 J) x) =ᵐ[volume] fun x =>
      unfoldedRadialPhase β ((|2*Real.pi*x|:ℝ):ℂ) • (𝓕 K) x := by
    filter_upwards [U,T,V] with x e t v
    exact v.symm.trans (e.trans (congrArg (fun a => _ • a) t))
  have cp : Continuous (fun x : ℝ => unfoldedRadialPhase β ((|2*Real.pi*x|:ℝ):ℂ)) := by
    unfold unfoldedRadialPhase
    fun_prop
  have eq := Measure.eq_of_ae_eq Q (actual_ray_Fourier_continuous JC JM)
    (cp.smul (actual_ray_Fourier_continuous KC KM))
  have Z : K=0 := by
    apply original_folded_harmonic_boost_impossible K J KC JC KM JM β hb
    filter_upwards with k
    have z : 2*Real.pi*(k/(2*Real.pi))=k := by field_simp [Real.pi_ne_zero]
    have h := congrFun eq (k/(2*Real.pi))
    rwa [actual_angular_wave_fourier_coordinates,actual_angular_wave_fourier_coordinates,z] at h
  rw [Z] at HK
  apply Lp.ext
  exact HK.trans (Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=volume)).symm

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_closed_ray_measured_Fourier_readback
#print axioms SAQG.Causal.Section10.original_entire_finite_harmonic_form_rejects_sharp_orientation
#print axioms SAQG.Causal.Section10.original_entire_finite_harmonic_form_rejects_folded_boost
