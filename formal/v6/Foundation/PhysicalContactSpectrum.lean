import Foundation.MarginalSpectrum

/-! Close the exact Gaussian scalar cyclic contact channel once the
joint angular Fourier marginal is verified. Frequencies are rescaled
from cycles to angular wavenumber; the density Jacobian is explicit. -/
set_option autoImplicit false
namespace SAQG.Foundation.PhysicalContactSpectrum
open MeasureTheory Filter
open scoped ENNReal
open AreaHilbert LogPolar GaussianContact MarginalSpectrum ContactAnalysis
open FrequencyResolvent LaplaceResolvent

noncomputable def scale : ℝ := 2*Real.pi
theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem mulLeft_embedding {c : ℝ} (hc : c ≠ 0) :
    MeasurableEmbedding (fun x : ℝ => c*x) :=
  (measurable_const.mul measurable_id).measurableEmbedding (fun _ _ h => mul_left_cancel₀ hc h)

theorem integral_frequency_rescale {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    (∫ ω : ℝ, g (c*ω)) = c⁻¹ * ∫ k : ℝ, g k := by
  rw [← (mulLeft_embedding hc.ne').integral_map g, Real.map_volume_mul_left hc.ne',
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 hc),
    smul_eq_mul]

noncomputable def angularDensity (a₁ a₂ w k : ℝ) : ℝ :=
  scale⁻¹ * density (gaussianChart a₁ a₂ w) (scale⁻¹*k)

theorem angularDensity_nonneg (a₁ a₂ w k : ℝ) :
    0 ≤ angularDensity a₁ a₂ w k :=
  mul_nonneg (inv_pos.2 scale_pos).le (density_nonnegative _ _)

theorem angularDensity_integrable {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) :
    Integrable (angularDensity a₁ a₂ w) := by
  let C := density (gaussianChart a₁ a₂ w)
  have hi : Integrable C := (physical_marginal_prepared hw a₁ a₂).1
  let m : ℝ → ℝ := fun k => scale⁻¹ * k
  have hmap : Measure.map m (volume : Measure ℝ) =
      ENNReal.ofReal |(scale⁻¹)⁻¹| • volume := Real.map_volume_mul_left (inv_pos.2 scale_pos).ne'
  have hi' : Integrable C (Measure.map m (volume : Measure ℝ)) := by
    rw [hmap]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  exact ((mulLeft_embedding (inv_pos.2 scale_pos).ne').integrable_map_iff.1 hi').const_mul _

theorem angularDensity_correlation {w : ℝ} (hw : 0 < w) (a₁ a₂ t : ℝ) :
    correlation a₁ a₂ w t = ∫ k : ℝ, angularDensity a₁ a₂ w k*Real.cos (k*t) := by
  rw [(physical_marginal_prepared hw a₁ a₂).2.2 t]
  let ρ := density (gaussianChart a₁ a₂ w)
  let g : ℝ → ℝ := fun k => ρ (scale⁻¹*k)*Real.cos (k*t)
  have h := integral_frequency_rescale scale_pos g
  calc
    _ = ∫ ω, g (scale*ω) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun ω => by
        change ρ ω * Real.cos (2*Real.pi*t*ω) =
          ρ (scale⁻¹ * (scale*ω)) * Real.cos (scale*ω*t)
        rw [← mul_assoc, inv_mul_cancel₀ scale_pos.ne', one_mul]
        have harg : 2*Real.pi*t*ω = scale*ω*t := by unfold scale; ring
        rw [harg])
    _ = scale⁻¹ * ∫ k, g k := h
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun k => by unfold g angularDensity; ring)

theorem angularDensity_normalized {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) :
    (∫ k, angularDensity a₁ a₂ w k) = 1 := by
  have h := angularDensity_correlation hw a₁ a₂ 0
  have hg := correlation_explicit hw a₁ a₂ 0
  simp [sech] at hg
  simpa [hg] using h.symm

noncomputable def angularStateRep (a₁ a₂ w k : ℝ) : ℂ :=
  (Real.sqrt (angularDensity a₁ a₂ w k) : ℂ)

theorem angularStateRep_sq (a₁ a₂ w k : ℝ) :
    ‖angularStateRep a₁ a₂ w k‖^2 = angularDensity a₁ a₂ w k := by
  unfold angularStateRep
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (angularDensity_nonneg ..)]

theorem angularStateRep_mem {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) :
    MemLp (angularStateRep a₁ a₂ w) 2 volume := by
  have hA := angularDensity_integrable hw a₁ a₂
  have he : AEStronglyMeasurable (angularStateRep a₁ a₂ w) volume :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable hA.aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm he).2
    (hA.congr (Eventually.of_forall (fun k => (angularStateRep_sq a₁ a₂ w k).symm)))

noncomputable def angularState {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) : LogL2 :=
  (angularStateRep_mem hw a₁ a₂).toLp _

theorem angularState_density {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) :
    (fun k => ‖angularState hw a₁ a₂ k‖^2) =ᵐ[volume] angularDensity a₁ a₂ w := by
  filter_upwards [(angularStateRep_mem hw a₁ a₂).coeFn_toLp] with k hk
  change ‖((angularStateRep_mem hw a₁ a₂).toLp _) k‖^2 = _
  rw [hk,angularStateRep_sq]

theorem angularState_nonzero {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) :
    angularState hw a₁ a₂ ≠ 0 := by
  intro h
  have hq : angularDensity a₁ a₂ w =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [(angularState_density hw a₁ a₂).symm,Lp.coeFn_zero (E := ℂ) (p := 2)
      (μ := (volume : Measure ℝ))] with k hd hz
    rw [hd,h,hz]
    simp
  have he := integral_congr_ae hq
  rw [angularDensity_normalized hw a₁ a₂, integral_zero] at he
  norm_num at he

theorem angularState_has_physical_ACF {w : ℝ} (hw : 0 < w) (a₁ a₂ t : ℝ) :
    correlation a₁ a₂ w t =
      ∫ k, ‖angularState hw a₁ a₂ k‖^2 * Real.cos (k*t) := by
  rw [angularDensity_correlation hw a₁ a₂ t]
  apply integral_congr_ae
  filter_upwards [angularState_density hw a₁ a₂] with k hk
  rw [hk]

/-- Exact scalar spectral model with the actual Gaussian state density.
Frequencies use radian wavenumber. This claim does not identify the
full planar generator or its unbounded operator domain. -/
theorem prepared_contact_spectral_equivalence
    {lam d w : ℝ} (hl : 0 < lam) (hd : 0 < d) (hw : 0 < w) (a₁ a₂ J : ℝ) :
    (∃ ψ : graph lam d, ψ ≠ 0 ∧ image lam d ψ =
      (J : ℂ) • InnerProductSpace.rankOne ℂ (angularState hw a₁ a₂) (angularState hw a₁ a₂)
        (input lam d ψ)) ↔ 1 = J*physicalGapKernel lam d (a₁^2+a₂^2) w :=
  actual_multiplication_rankOne hl.le hd _ (angularState_nonzero hw a₁ a₂)
    (exact_kernel_from_fourier_autocorrelation hl hd hw _ _ _
      (angularState_has_physical_ACF hw a₁ a₂))


theorem prepared_unique_bound_energy
    {lam J w : ℝ} (hl : 0 < lam) (hJ : 0 < J) (hw : 0 < w) (a₁ a₂ : ℝ) :
    ∃! d : ℝ, 0 < d ∧
      ∃ ψ : graph lam d, ψ ≠ 0 ∧ image lam d ψ =
        (J : ℂ) • InnerProductSpace.rankOne ℂ (angularState hw a₁ a₂) (angularState hw a₁ a₂)
          (input lam d ψ) := by
  obtain ⟨d,hd,hu⟩ := unique_positive_spectralRoot (w := w) (s := a₁^2+a₂^2)
      hl hJ (by positivity)
  refine ⟨d,⟨hd.1,(prepared_contact_spectral_equivalence hl hd.1 hw a₁ a₂ J).2 hd.2⟩,?_⟩
  intro e he
  exact hu e ⟨he.1,(prepared_contact_spectral_equivalence hl he.1 hw a₁ a₂ J).1 he.2⟩

end SAQG.Foundation.PhysicalContactSpectrum
