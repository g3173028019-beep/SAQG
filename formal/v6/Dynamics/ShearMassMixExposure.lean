import Dynamics.ShearUnequalSlopeComparison
import Dynamics.MixedPairMeasure
import Dynamics.ShearCommutingMoments

/-! §15.5 strict unequal-mass comparison on the actual continuous load
measure, with no globally measurable eigenvectors. The hypothesis of
positive unequal spectral mass is exactly the source’s strictness premise. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum
open scoped Topology ENNReal BigOperators Interval
noncomputable section
set_option maxHeartbeats 800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def massMixSampler (S : SpectralPort ι) (x a b : ℝ) : Kernel (ℝ×ℝ) ResolvedPair :=
  (pairSamplingKernel S (max 0 (x+a+b))).comap
    (clippedLoad x (max 0 (x+a+b)) (le_max_left _ _))
    (clippedLoad_measurable x (max 0 (x+a+b)) (le_max_left _ _))

private instance massMixSampler_markov (S : SpectralPort ι) (x a b : ℝ) :
    IsMarkovKernel (massMixSampler S x a b) := by unfold massMixSampler; infer_instance

def trueLoadedResolvedExposure (S : SpectralPort ι) (x a b : ℝ) : Measure ResolvedPair :=
  massMixSampler S x a b ∘ₘ exposureMeasure a b

private instance trueLoadedResolvedExposure_finite (S : SpectralPort ι) (x a b : ℝ) :
    IsFiniteMeasure (trueLoadedResolvedExposure S x a b) := by
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  unfold trueLoadedResolvedExposure
  infer_instance

def trueLoadedPairMassExposure (S : SpectralPort ι) (x a b : ℝ) : Measure (ℝ×ℝ) :=
  (trueLoadedResolvedExposure S x a b).map Prod.fst

private instance trueLoadedPairMassExposure_finite (S : SpectralPort ι) (x a b : ℝ) :
    IsFiniteMeasure (trueLoadedPairMassExposure S x a b) := by
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  unfold trueLoadedPairMassExposure
  exact Measure.isFiniteMeasure_map _ _

private theorem local_sample_at_real_load (S : SpectralPort ι) (x a b : ℝ) (q : ℝ×ℝ)
    (U : q.1∈Ioc 0 a) (V : q.2∈Ioc 0 b) (C : 0≤x+q.1+q.2) :
    massMixSampler S x a b q =
      pairSamplingKernel S (max 0 (x+a+b))
        ⟨x+q.1+q.2,C,(by linarith [U.2,V.2] : x+q.1+q.2≤x+a+b).trans (le_max_right _ _)⟩ := by
  unfold massMixSampler
  rw [Kernel.comap_apply]
  congr 1
  apply Subtype.ext
  change max 0 (min (max 0 (x+a+b)) (x+q.1+q.2))=_
  rw [min_eq_right, max_eq_right C]
  exact (by linarith [U.2,V.2] : x+q.1+q.2≤x+a+b).trans (le_max_right _ _)

theorem true_loaded_pair_mass_gap (S : SpectralPort ι) (x a b δ : ℝ)
    (X : 0≤x) (G : ∀ i,δ≤S.mass i^2) :
    ∀ᵐ p ∂trueLoadedPairMassExposure S x a b, p∈Ici δ ×ˢ Ici δ := by
  classical
  let E : Set (ℝ×ℝ) := Ici δ ×ˢ Ici δ
  have Eμ : MeasurableSet E := measurableSet_Ici.prod measurableSet_Ici
  unfold trueLoadedPairMassExposure trueLoadedResolvedExposure
  rw [ae_map_iff (p:=fun p=>p∈E) measurable_fst.aemeasurable Eμ]
  have H : MeasurableSet {r : ResolvedPair | r.1∈E} := Eμ.preimage measurable_fst
  rw [Measure.ae_comp_iff H]
  filter_upwards [exposure_support_inner a b] with q Q
  have C : 0≤x+q.1+q.2 := by linarith [Q.1.1,Q.2.1]
  rw [local_sample_at_real_load S x a b q Q.1 Q.2 C]
  rw [ae_iff]
  have K : MeasurableSet {r : ResolvedPair | ¬r.1∈E} := H.compl
  rw [←lintegral_indicator_one K]
  let f : ResolvedPair→ℝ≥0∞ := {r | r.1∉E}.indicator 1
  have MF : Measurable f := measurable_const.indicator K
  let j : LoadRange (max 0 (x+a+b)) :=
    ⟨x+q.1+q.2,C,(by linarith [Q.1.2,Q.2.2] : x+q.1+q.2≤x+a+b).trans (le_max_right _ _)⟩
  change (∫⁻ r,f r ∂pairSamplingKernel S (max 0 (x+a+b)) j)=0
  rw [lintegral_samplingKernel _ _ _ f MF]
  have J (ij : ι×ι) : ((loadedPort S (x+q.1+q.2) C).mass ij.1,
      (loadedPort S (x+q.1+q.2) C).mass ij.2)∈E :=
    ⟨loaded_gap S _ δ C G ij.1,loaded_gap S _ δ C G ij.2⟩
  simp [f,j,J]

def measuredMassPairMomentumSlope (p : ℝ×ℝ) : ℝ :=
  ∫ u,parameterFraction u*((mix u p.1 p.2)⁻¹)^2 ∂parameterMeasure

def measuredMassPairOffsetSlope (p : ℝ×ℝ) : ℝ := 1/(6*p.1*p.2)

private theorem measuredMassPairMomentumSlope_measurable : Measurable measuredMassPairMomentumSlope := by
  have F : Measurable (fun q : (ℝ×ℝ)×ℝ=>parameterFraction q.2*((mix q.2 q.1.1 q.1.2)⁻¹)^2) := by
    unfold mix parameterFraction
    fun_prop
  exact F.stronglyMeasurable.integral_prod_right'.measurable

private theorem measured_pair_slope_compare (p : ℝ×ℝ) (P : 0<p.1) (Q : 0<p.2) :
    0≤measuredMassPairMomentumSlope p ∧ measuredMassPairMomentumSlope p≤measuredMassPairOffsetSlope p ∧
      (p.1≠p.2 → measuredMassPairMomentumSlope p<measuredMassPairOffsetSlope p) := by
  have J := actual_unequal_pair_slope_offset_comparison _ _ P Q
  change (∫ u in (0:ℝ)..1,parameterFraction u*((mix u p.1 p.2)⁻¹)^2)≤1/(6*p.1*p.2) ∧
    (p.1≠p.2→(∫ u in (0:ℝ)..1,parameterFraction u*((mix u p.1 p.2)⁻¹)^2)<1/(6*p.1*p.2)) at J
  rw [intervalIntegral.integral_of_le zero_le_one] at J
  refine ⟨?_,J⟩
  unfold measuredMassPairMomentumSlope
  apply integral_nonneg_of_ae
  filter_upwards [parameter_ae] with u U
  exact mul_nonneg (mul_nonneg U.1.le (sub_nonneg.2 U.2.le)) (sq_nonneg _)

/-- Use the actual joint measured level sampler. No independently selected
normalized density is a hypothesis, and the strictness event is measured in
the source's positive weighted pair distribution. -/
theorem actual_true_load_exposure_mixing_slope (S : SpectralPort ι) (M x a b δ : ℝ)
    (M0 : 0<M) (X : 0≤x) (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) :
    let μ := trueLoadedPairMassExposure S x a b
    let γpair := -(commutingCM M/2)*(∫ p,measuredMassPairMomentumSlope p ∂μ)
    let gOffset := -(commutingCM M/2)*(∫ p,measuredMassPairOffsetSlope p ∂μ)
    gOffset≤γpair ∧ (0<μ {p | p.1≠p.2}→gOffset<γpair) := by
  let μ := trueLoadedPairMassExposure S x a b
  let f := measuredMassPairMomentumSlope
  let g := measuredMassPairOffsetSlope
  have Q := true_loaded_pair_mass_gap S x a b δ X G
  have R : ∀ᵐ p ∂μ, 0≤f p ∧ f p≤g p ∧ (p.1≠p.2 → f p<g p) := by
    filter_upwards [Q] with p P
    exact measured_pair_slope_compare p (D.trans_le P.1) (D.trans_le P.2)
  have B : ∀ᵐ p ∂μ,0≤g p ∧ g p≤1/(6*δ*δ) := by
    filter_upwards [Q] with p P
    have P1 := D.trans_le P.1
    have P2 := D.trans_le P.2
    unfold g measuredMassPairOffsetSlope
    refine ⟨by positivity,(div_le_div_iff₀ (by positivity) (by positivity)).2 ?_⟩
    nlinarith [mul_le_mul P.1 P.2 D.le P1.le]
  have Ig : Integrable g μ := by
    have Mg : Measurable g := by unfold g measuredMassPairOffsetSlope; fun_prop
    refine (integrable_const (1/(6*δ*δ))).mono' Mg.aestronglyMeasurable ?_
    filter_upwards [B] with p P
    rw [Real.norm_eq_abs,abs_of_nonneg P.1]
    exact P.2
  have If : Integrable f μ := by
    refine Ig.mono' measuredMassPairMomentumSlope_measurable.aestronglyMeasurable ?_
    filter_upwards [R] with p P
    rw [Real.norm_eq_abs,abs_of_nonneg P.1]
    exact P.2.1
  have H0 : 0<commutingCM M/2 := by unfold commutingCM; positivity
  have I : (∫ p,f p ∂μ)≤∫ p,g p ∂μ := integral_mono_ae If Ig (R.mono fun _ H=>H.2.1)
  refine ⟨mul_le_mul_of_nonpos_left I (neg_nonpos.2 H0.le),fun visible=>?_⟩
  have J : 0<∫ p,g p-f p ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (R.mono fun _ P=>sub_nonneg.2 P.2.1) (Ig.sub If)]
    have E : ({p : ℝ×ℝ | p.1≠p.2} : Set (ℝ×ℝ)) ≤ᵐ[μ] Function.support (fun p=>g p-f p) := by
      filter_upwards [R] with p P N
      exact (sub_pos.2 (P.2.2 N)).ne'
    exact visible.trans_le (measure_mono_ae E)
  rw [integral_sub Ig If] at J
  exact mul_lt_mul_of_neg_left (sub_pos.1 J) (neg_neg_of_pos H0)

/-- The exact uniform Feynman parameter factors off the originally
measured positive loaded mass-pair law; this is not an eigenvector choice. -/
theorem true_resolved_exposure_factors (S : SpectralPort ι) (x a b : ℝ) (X : 0≤x) :
    trueLoadedResolvedExposure S x a b=(trueLoadedPairMassExposure S x a b).prod parameterMeasure := by
  classical
  let _ := parameter_probability
  ext E HE
  let g : ResolvedPair→ℝ≥0∞ := E.indicator 1
  have G : Measurable g := measurable_const.indicator HE
  let f (p : ℝ×ℝ) := ∫⁻ u,g (p,u) ∂parameterMeasure
  have MF : Measurable f := G.lintegral_prod_right'
  rw [←lintegral_indicator_one HE,←lintegral_indicator_one HE,lintegral_prod _ G.aemeasurable,
    trueLoadedPairMassExposure,lintegral_map MF measurable_fst]
  change (∫⁻ q,g q ∂trueLoadedResolvedExposure S x a b)=
    ∫⁻ q,f q.1 ∂trueLoadedResolvedExposure S x a b
  unfold trueLoadedResolvedExposure
  have MGA : Measurable (fun q : ResolvedPair=>f q.1) := MF.comp measurable_fst
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) G.aemeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _) MGA.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [exposure_support_inner a b] with q Q
  have C : 0≤x+q.1+q.2 := by linarith [Q.1.1,Q.2.1]
  rw [local_sample_at_real_load S x a b q Q.1 Q.2 C,
    lintegral_samplingKernel _ _ _ _ G,lintegral_samplingKernel _ _ _ _ MGA]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  let r := ((loadedPort S (x+q.1+q.2) C).mass i.1,(loadedPort S (x+q.1+q.2) C).mass i.2)
  change f r=(∫⁻ _ : ℝ,f r ∂parameterMeasure)
  rw [lintegral_const,measure_univ,mul_one]

def trueLoadedCommonOffsetGuide (S : SpectralPort ι) (M x a b : ℝ) (t : ℝ) : ℝ :=
  commutingCM M*commutingStaticKernelMoment
    ((trueLoadedResolvedExposure S x a b).map massSquaredMix) 1 t

private theorem measured_mix_floor {a b u δ : ℝ} (A : δ≤a) (B : δ≤b)
    (U : u∈Icc (0:ℝ) 1) : δ≤mix u a b := by
  calc
    δ=(1-u)*δ+u*δ := by ring
    _≤_ := add_le_add (mul_le_mul_of_nonneg_left A (sub_nonneg.2 U.2))
      (mul_le_mul_of_nonneg_left B U.1)

/-- Differentiating the actual common identity offset (all loaded
levels shift by the same t, at fixed measured spectral weights)
gives precisely the offset comparator used by dsp:shift. -/
theorem true_loaded_common_offset_derivative (S : SpectralPort ι) (M x a b δ : ℝ)
    (X : 0≤x) (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) :
    deriv (trueLoadedCommonOffsetGuide S M x a b) 0/12 =
      -(commutingCM M/2)*(∫ p,measuredMassPairOffsetSlope p ∂trueLoadedPairMassExposure S x a b) := by
  let ν := trueLoadedResolvedExposure S x a b
  let μ := trueLoadedPairMassExposure S x a b
  let η := ν.map massSquaredMix
  let _ := parameter_probability
  have MM : Measurable massSquaredMix := by unfold massSquaredMix mix; fun_prop
  let _ : IsFiniteMeasure η := ν.isFiniteMeasure_map _
  have GAP : ∀ᵐ q ∂ν, q.1∈Ici δ ×ˢ Ici δ ∧ q.2∈Ioo (0:ℝ) 1 := by
    rw [show ν=μ.prod parameterMeasure from true_resolved_exposure_factors S x a b X]
    have Q : MeasurableSet {q : ResolvedPair | q.1∈Ici δ ×ˢ Ici δ ∧ q.2∈Ioo (0:ℝ) 1} :=
      ((measurableSet_Ici.prod measurableSet_Ici).preimage measurable_fst).inter
        (measurableSet_Ioo.preimage measurable_snd)
    apply (Measure.ae_prod_iff_ae_ae Q).2
    filter_upwards [true_loaded_pair_mass_gap S x a b δ X G] with p P
    filter_upwards [parameter_ae] with u U
    exact ⟨P,U⟩
  have floor : ∀ᵐ y ∂η,δ≤y := by
    unfold η
    rw [ae_map_iff (p:=fun y : ℝ=>δ≤y) MM.aemeasurable
      (measurableSet_Ici : MeasurableSet (Ici δ))]
    filter_upwards [GAP] with q Q
    change δ≤mix q.2 q.1.1 q.1.2
    exact measured_mix_floor Q.1.1 Q.1.2 ⟨Q.2.1.le,Q.2.2.le⟩
  have DH := (commutingStaticKernelMoment_derivative η 1 δ 0 floor (by linarith)).const_mul (commutingCM M)
  have DR : deriv (trueLoadedCommonOffsetGuide S M x a b) 0 =
      -commutingCM M*(∫ y,(y⁻¹)^2 ∂η) := by
    have H : HasDerivAt (trueLoadedCommonOffsetGuide S M x a b)
      (commutingCM M*((-(1:ℝ))*commutingStaticKernelMoment η 2 0)) 0 := DH
    rw [H.deriv]
    simp [commutingStaticKernelMoment,neg_mul]
  let f := fun q : ResolvedPair => ((massSquaredMix q)⁻¹)^2
  have mf : Measurable f := by unfold f massSquaredMix mix; fun_prop
  have IF : Integrable f ν := by
    refine (integrable_const ((δ⁻¹)^2)).mono' mf.aestronglyMeasurable ?_
    filter_upwards [GAP] with q Q
    have E : δ≤massSquaredMix q :=
      measured_mix_floor Q.1.1 Q.1.2 ⟨Q.2.1.le,Q.2.2.le⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (inv_nonneg.2 (D.trans_le E).le) (inv_anti₀ D E) 2
  have E : (∫ y,(y⁻¹)^2 ∂η)=6*(∫ p,measuredMassPairOffsetSlope p ∂μ) := by
    unfold η
    rw [integral_map MM.aemeasurable (by fun_prop)]
    change (∫ q,f q ∂ν)=_
    have Rel : ν=μ.prod parameterMeasure := true_resolved_exposure_factors S x a b X
    rw [Rel] at IF ⊢
    rw [integral_prod _ IF,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [true_loaded_pair_mass_gap S x a b δ X G] with p P
    have J := actual_pair_offset_inverse_square p.1 p.2 (D.trans_le P.1) (D.trans_le P.2)
    change (∫ u in (0:ℝ)..1,((mix u p.1 p.2)⁻¹)^2)=_ at J
    rw [intervalIntegral.integral_of_le zero_le_one] at J
    change (∫ u,((mix u p.1 p.2)⁻¹)^2 ∂parameterMeasure)=_
    unfold parameterMeasure
    rw [J]
    unfold measuredMassPairOffsetSlope
    field_simp [(D.trans_le P.1).ne',(D.trans_le P.2).ne']
  rw [DR,E]
  ring

#print axioms true_loaded_common_offset_derivative
#print axioms actual_true_load_exposure_mixing_slope
end
end SAQG.Full.Dynamics
