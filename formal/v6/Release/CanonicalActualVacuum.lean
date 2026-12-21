import Release.CanonicalVacuumCutoff
import Release.CanonicalTransverseTail
import Release.MeasuredVacuum
import Release.ActualRecordInverseCalibration

/-! The original §35 actual channel: no global bounded log coefficient
at t=0, no unspecified coupling limit, and no guessed record offset.
Both phase-space pieces and the actual released inverse moments are used
with the same measured mixed pair response. -/
namespace SAQG.Release.CanonicalActualVacuum
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.ProfileThreshold SAQG.Release.ActualInverseMoments
open SAQG.Release.InverseMoments SAQG.Release.ReleasedMeasureUnique
open SAQG.Release.ActualIncomingProfiles
open SAQG.Release.CanonicalTransverseTail SAQG.Release.CanonicalVacuumCutoff
open SAQG.Release.FourDimensional SAQG.Release.MeasuredVacuum
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 950000

def channelStrength (β F s : ℝ) : ℝ :=
  9/(960*Real.pi^2*F)+(max (1-β/s) 0)^((5:ℝ)/2)/(1920*Real.pi^2*F)

theorem channelStrength_tendsto (β F : ℝ) :
    Tendsto (channelStrength β F) atTop (𝓝 (19/(1920*Real.pi^2*F))) := by
  have hβ : Tendsto (fun s : ℝ => β/s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hMax : Tendsto (fun s : ℝ => max (1-β/s) 0) atTop (𝓝 1) := by
    simpa using (hβ.const_sub 1).max (tendsto_const_nhds (x:=(0:ℝ)))
  have hPow : Tendsto (fun s : ℝ => (max (1-β/s) 0)^((5:ℝ)/2)) atTop (𝓝 1) := by
    have h := (Real.continuousAt_rpow_const 1 ((5:ℝ)/2) (.inl one_ne_zero)).tendsto.comp hMax
    simpa only [Function.comp_def, Real.one_rpow] using h
  have h := (hPow.div_const (1920*Real.pi^2*F)).const_add (9/(960*Real.pi^2*F))
  convert h using 1
  congr 1
  by_cases hF : F=0
  · simp [hF]
  · field_simp [hF,Real.pi_ne_zero]
    ring

theorem weight_is_strength (β F : ℝ) (H : ℝ→ℝ) {s : ℝ} (hs : 0<s) :
    weight β F H s = channelStrength β F s * H s^2 := by
  unfold weight channelStrength gravWeight
  rw [scalarWeight_rev_profiles β F H hs]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_canonical_vacuum_without_origin_envelope (S : SpectralPort ι)
    (M x a b δ η mφ m q : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (hδ : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hm : 0<m) (hq : 0≤q) (N : Measure ℝ) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    let τ := 1/moment P 0 0
    let χ := 1+η^2*(τ^2*moment P 1 0-1)
    let ρ := weight (4*mφ^2) F (spacelikeH P)
    let ν := ENNReal.ofReal F • N
    let κ := 1-χ*SpectralMass.B₀ ρ
    let C₀ := M*a*b/(16*Real.pi^2)
    let cInf := 19/(1920*Real.pi^2*F)
    let D := fun z : ℝ =>
      (1+(RecordResolvent.offset ν η τ z-χ*z)*SpectralMass.V ρ z)/κ
    RetardedPresentation Q M F N → 0<κ →
      (Tendsto (fun L : ℝ => (m*Real.exp L)*
        (SpectralMass.B₀ ρ-(m*Real.exp L)*SpectralMass.V ρ (m*Real.exp L))/L^3)
        atTop (𝓝 (cInf*C₀^2/(3*F^2)))) ∧
      (Tendsto (fun L : ℝ => m*Real.exp L * Real.log (D (m*Real.exp L))/L^3)
        atTop (𝓝 (χ*(cInf*C₀^2/(3*F^2))/κ))) ∧
      ¬ IntegrableOn (fun p : Momentum => Real.log (D (‖p‖^2))) {p | q<‖p‖^2} := by
  intro Q F P τ χ ρ ν κ C₀ cInf D hRet hκ
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ
    hM hx ha hb hδ hg).1
  have hQ : Q.mu univ≠0 := by
    intro h0
    unfold F MixedInverse.physicalInertia at hF
    simp [Measure.real_def,h0] at hF
  have : IsFiniteMeasure Q.mu := Q.finite
  have : IsProbabilityMeasure P := normalized_actual_clamped_probability Q hQ
  have hMass : 0<Q.mu.real univ := ENNReal.toReal_pos hQ (measure_ne_top _ _)
  have hP : ∀ᵐ t ∂P, Q.minGap≤t := Measure.ae_smul_measure Q.gap _
  have hI0 := ActualRecordInverseCalibration.gapped_probability_inverse_pos P Q.minGap Q.gap_pos hP
  have hτ : 0≤τ := (one_div_pos.mpr hI0).le
  have hN := inverse_moments_of_every_actual_retarded_presentation S M x a b δ
    hM hx ha hb hδ hg N hRet
  have hNInv : Integrable (fun t : ℝ => t⁻¹) N := by
    have he : kernel 0 0 = fun t : ℝ => t⁻¹ := by funext t; simp [kernel]
    rw [← he]
    exact hN.1
  have hν : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) ν :=
    (hNInv.smul_measure ENNReal.ofReal_ne_top).integrableOn
  have hN₂ : 0≤moment N 1 0 := by
    apply integral_nonneg
    intro t
    unfold kernel
    simp only [pow_one,add_zero]
    exact inv_nonneg.mpr (mul_self_nonneg _)
  have hVar : 0≤moment P 1 0-(moment P 0 0)^2 := by
    rw [hN.2.2.2] at hN₂
    have he := mul_nonneg hN₂ hF.le
    rwa [div_mul_cancel₀ _ hF.ne'] at he
  have hχ : 0<χ := by
    change 0<1+η^2*((1/moment P 0 0)^2*moment P 1 0-1)
    have h : (1/moment P 0 0)^2*moment P 1 0-1 =
        (moment P 1 0-(moment P 0 0)^2)/(moment P 0 0)^2 := by
      field_simp [hI0.ne']
    rw [h]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (div_nonneg hVar (sq_nonneg _)))
  let H := spacelikeH P
  let β : ℝ := 4*mφ^2
  let c := channelStrength β F
  let K := measurablePairExtension Q M
  have hH := actual_spacelikeH_continuous P Q.minGap Q.gap_pos hP
  have hρM : Measurable ρ := by
    change Measurable (weight β F H)
    have hHm : Measurable H := hH.measurable
    unfold weight gravWeight scalarWeight
    fun_prop
  have hρ : ∀ s≥0, 0≤ρ s := fun s hs=>weight_nonneg β F H hF s hs
  have hρI := weight_integrable β F H (by dsimp [β]; positivity) hF hH.measurable
    (actual_profile_sq_integrable S M x a b δ hM hx ha hb hδ hg)
  have hcM : Measurable c := by unfold c channelStrength; fun_prop
  have hK (s : ℝ) (hs : 0<s) : F*s*H s=K s := by
    change F*s*spacelikeH P s=K s
    rw [actual_spacelikeH_eq_average P Q.minGap s Q.gap_pos hs.le hP]
    unfold P normalizedActualClamped K
    rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
    change F*s*((Q.mu.real univ)⁻¹*Q.response s)=s*(M/(32*Real.pi^2))*Q.response s
    unfold F MixedInverse.physicalInertia
    field_simp [Real.pi_ne_zero,hMass.ne']
  have hTail (s : ℝ) (hs : m<s) : ρ s=c s*(K s/(F*s))^2 := by
    have hs' := hm.trans hs
    change weight β F H s=c s*(K s/(F*s))^2
    rw [weight_is_strength β F H hs',← hK s hs',mul_div_cancel_left₀ _ (mul_pos hF hs').ne']
  have hKtv : Tendsto (fun t : ℝ => K (m*Real.exp t)/t) atTop (𝓝 C₀) := by
    apply (physical_pair_log_coordinate S M x a b δ m hM.le hx ha.le hb.le hδ hg hm).congr
    intro t
    exact congrArg (fun v : ℝ => v/t)
      (pairKernel_single_shear_measure S M x a b δ _ hx hδ hg (by positivity))
  exact canonical_vacuum_without_origin_envelope ν ρ c K m F χ C₀ cInf η τ q
    hm hF hχ hκ (by dsimp [cInf]; positivity) (by dsimp [C₀]; positivity)
    hρM hρ hρI hcM (pairExtension_measurable Q M) hKtv (channelStrength_tendsto β F)
    hTail hτ hν hq

#print axioms channelStrength_tendsto
#print axioms weight_is_strength
#print axioms actual_canonical_vacuum_without_origin_envelope
end
end SAQG.Release.CanonicalActualVacuum
