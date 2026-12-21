import Dynamics.MixedPairAnalytic

/-! The physical massless residue is calibrated from the same mixed
measure and exact guide log, not posited in an independent inverse. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped Topology MeasureTheory
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem shearMeasure_response_zero (P : PositiveShearMeasure) :
    P.response 0 = P.mu.real univ := by
  unfold PositiveShearMeasure.response
  have he : (fun s : ℝ => s/(s+0)) =ᵐ[P.mu] fun _ => (1:ℝ) := by
    filter_upwards [P.gap] with s hs
    simp [(P.gap_pos.trans_le hs).ne']
  rw [integral_congr_ae he,integral_const,smul_eq_mul,mul_one]

theorem physical_pair_exposure_at_zero (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    pairIntegral S.dynamics x a b 0 = Real.pi *
      (∫ q, loadedExposureResponse S x δ 0 hd hg q ∂exposureMeasure a b) := by
  have hI := pair_integrable_all S.dynamics x a b 0 δ hx hd (S.dynamics_gap δ hg)
  change Integrable (pairBody S.dynamics x 0) ((exposureMeasure a b).prod volume) at hI
  have hfin : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  unfold pairIntegral responseMeasure
  rw [integral_prod _ hI, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [exposure_support_inner a b] with q hq
  have hc : 0 ≤ x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
  unfold loadedExposureResponse
  rw [dite_eq_left hc]
  have H := loadedFixed_euclidean_shear S (x+q.1+q.2) δ 0 hc hd hg
  simpa [pairBody] using H

/-- The total mass of the physical mixed measure is exactly the
independently computed normalized rectangular guide work. -/
theorem mixed_exposure_mass_eq_guide (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    (mixedExposureShearMeasure S x a b δ hx hd hg).mu.real univ =
      8*Real.pi*guideWorkJ S.dynamics x a b := by
  have H := physical_pair_exposure_at_zero S x a b δ hx hd hg
  rw [← mixedExposure_response S x a b δ 0 hx hd hg (by norm_num),
    shearMeasure_response_zero,pair_zero_static S.dynamics x a b δ hx ha hb hd (S.dynamics_gap δ hg)] at H
  unfold guideWorkJ
  rw [mul_div_cancel₀ _ (by positivity : 8*Real.pi ≠ 0)]
  exact (mul_left_cancel₀ Real.pi_ne_zero H).symm

theorem mixed_pair_complex_factor_calibrated (S : SpectralPort ι) (M x a b δ : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    pairComplexFactor (mixedExposureShearMeasure S x a b δ hx hd hg) M 0 =
      ((M*guideWorkJ S.dynamics x a b/(4*Real.pi):ℝ):ℂ) := by
  rw [pairComplexFactor_zero,mixed_exposure_mass_eq_guide S x a b δ hx ha hb hd hg]
  congr 1
  field_simp [Real.pi_ne_zero]; ring

/-- The actual inverse has a calibrated simple massless pole in a
punctured complex neighborhood whenever the measured inertia is
nonzero. This is stronger than a one-sided spacelike slope but does
not assert a global representation of the inverse. -/
theorem mixed_pair_inverse_massless_residue (S : SpectralPort ι) (M x a b δ : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hF : M*guideWorkJ S.dynamics x a b/(4*Real.pi) ≠ 0) :
    Tendsto (fun z : ℂ => z*(pairResponseComplex
      (mixedExposureShearMeasure S x a b δ hx hd hg) M z)⁻¹)
      (𝓝[≠] (0:ℂ)) (𝓝 (((M*guideWorkJ S.dynamics x a b/(4*Real.pi):ℝ):ℂ)⁻¹)) := by
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  have h₀ : (0:ℂ) ∈ pairComplexDomain P :=
    pairComplexDomain_of_gap P 0 (show -(4*δ) < (0:ℂ).re by simp; linarith)
  have hO := pairComplexDomain_open P
  have hC : ContinuousAt (pairComplexFactor P M) 0 :=
    ((pairComplexFactor_analytic P M).analyticAt (hO.mem_nhds h₀)).continuousAt
  have hEq : pairComplexFactor P M 0 = ((M*guideWorkJ S.dynamics x a b/(4*Real.pi):ℝ):ℂ) :=
    mixed_pair_complex_factor_calibrated S M x a b δ hx ha hb hd hg
  have hn : pairComplexFactor P M 0 ≠ 0 := by rw [hEq]; exact_mod_cast hF
  have H := (hC.continuousWithinAt (s:=({0}:Set ℂ)ᶜ)).tendsto.inv₀ hn
  rw [hEq] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℂ)ᶜ),
    nhdsWithin_le_nhds (hO.mem_nhds h₀)] with z hz hD
  have hz' : z ≠ 0 := hz
  change (pairComplexFactor P M z)⁻¹ = z * (pairResponseComplex P M z)⁻¹
  rw [pairComplexFactor_decompose P M z hD,mul_inv, ← mul_assoc,mul_inv_cancel₀ hz',one_mul]

theorem physical_pair_static_positive (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    0 < pairIntegral S.dynamics x a b 0 := by
  have hI := pair_integrable_all S.dynamics x a b 0 δ hx hd (S.dynamics_gap δ hg)
  have hAE : ∀ᵐ q ∂responseMeasure a b, 0 < pairBody S.dynamics x 0 q := by
    filter_upwards [exposure_support a b] with q hq
    have hc : 0 ≤ x+q.1.1+q.1.2 := by linarith [hq.1.1,hq.2.1]
    have hE : 0 ≤ magSq q.2 := by unfold magSq; positivity
    have H := (compressedPort_bound S.dynamics (x+q.1.1+q.1.2) _ δ hc hE hd
      (S.dynamics_gap δ hg)).1
    simpa [pairBody] using mul_pos H H
  apply (integral_pos_iff_support_of_nonneg_ae (hAE.mono (fun _ h => h.le)) hI).2
  have hS : Function.support (pairBody S.dynamics x 0) =ᵐ[responseMeasure a b] univ := by
    filter_upwards [hAE] with q hq
    simp [Function.mem_support,hq.ne']
  rw [measure_congr hS]
  unfold responseMeasure
  rw [← univ_prod_univ,Measure.prod_prod]
  have hp : 0 < exposureMeasure a b univ := by
    unfold exposureMeasure
    rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ,
      Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero]
    exact ENNReal.mul_pos_iff.2 ⟨ENNReal.ofReal_pos.2 ha,ENNReal.ofReal_pos.2 hb⟩
  exact ENNReal.mul_pos_iff.2 ⟨hp,Measure.measure_univ_pos.2 (NeZero.ne (volume : Measure (ℝ×ℝ)))⟩

theorem mixed_pair_inverse_massless_residue_positive (S : SpectralPort ι)
    (M x a b δ : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    Tendsto (fun z : ℂ => z*(pairResponseComplex
      (mixedExposureShearMeasure S x a b δ hx hd hg) M z)⁻¹)
      (𝓝[≠] (0:ℂ)) (𝓝 (((M*guideWorkJ S.dynamics x a b/(4*Real.pi):ℝ):ℂ)⁻¹)) := by
  have h := physical_pair_static_positive S x a b δ hx ha hb hd hg
  rw [pair_zero_static S.dynamics x a b δ hx ha.le hb.le hd (S.dynamics_gap δ hg)] at h
  have hj : 0 < guideWorkJ S.dynamics x a b := by
    unfold guideWorkJ
    exact div_pos (pos_of_mul_pos_right h Real.pi_pos.le) (by positivity)
  exact mixed_pair_inverse_massless_residue S M x a b δ hx ha.le hb.le hd hg
    (by positivity : 0 < M*guideWorkJ S.dynamics x a b/(4*Real.pi)).ne'

#print axioms mixed_exposure_mass_eq_guide
#print axioms mixed_pair_inverse_massless_residue
#print axioms mixed_pair_inverse_massless_residue_positive
end SAQG.Full.Dynamics
