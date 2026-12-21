import Dynamics.ShearMassMixExposure

/-! Tie the §15.5 measured mass-mixing comparison to the actual
squared-frequency inverse moment, not a surrogate slope fitted to
the same static value. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum
open scoped ENNReal Topology Interval
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_mixed_resolved_pushforward_eq (S : SpectralPort ι) (x a b δ : ℝ)
    (X : 0≤x) (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) :
    (mixedExposureShearMeasure S x a b δ X D G).mu=
      ((trueLoadedResolvedExposure S x a b).withDensity (boundedPairDensity δ)).map resolvedPole := by
  let L := clippedLoad x (max 0 (x+a+b)) (le_max_left _ _)
  let Λ := exposureMeasure a b
  let k := (pairSamplingKernel S (max 0 (x+a+b))).comap L
    (clippedLoad_measurable x (max 0 (x+a+b)) (le_max_left _ _))
  let p := exposurePairKernel S x a b δ
  let _ := exposurePairKernel_finite S x a b δ D
  let _ : IsFiniteMeasure Λ := by unfold Λ exposureMeasure; infer_instance
  let _ : IsMarkovKernel k := by unfold k; infer_instance
  ext A hA
  let g : ℝ→ℝ≥0∞ := A.indicator 1
  have Gm : Measurable g := measurable_const.indicator hA
  have Fm : Measurable (fun q : ResolvedPair=>g (resolvedPole q)) := Gm.comp resolvedPole_measurable
  have M := boundedPairDensity_measurable δ
  change (p ∘ₘ Λ) A=((k ∘ₘ Λ).withDensity (boundedPairDensity δ)).map resolvedPole A
  rw [←lintegral_indicator_one hA,←lintegral_indicator_one hA]
  change (∫⁻ s,g s ∂(p ∘ₘ Λ))=∫⁻ s,g s ∂(((k ∘ₘ Λ).withDensity (boundedPairDensity δ)).map resolvedPole)
  rw [lintegral_map Gm resolvedPole_measurable,lintegral_withDensity_eq_lintegral_mul _ M Fm]
  let P : ResolvedPair→ℝ≥0∞ := fun q=>boundedPairDensity δ q*g (resolvedPole q)
  have PM : Measurable P := M.mul Fm
  change (∫⁻ s,g s ∂(p ∘ₘ Λ))=∫⁻ q : ResolvedPair,P q ∂(k ∘ₘ Λ)
  rw [Measure.lintegral_bind (Kernel.aemeasurable _ ) Gm.aemeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _) PM.aemeasurable]
  apply lintegral_congr
  intro q
  have MM : Measurable (Function.uncurry fun (_ : LoadRange (max 0 (x+a+b)))=>boundedPairDensity δ) :=
    M.comp measurable_snd
  unfold p exposurePairKernel resolvedPairKernel weightedPairKernel k
  rw [Kernel.comap_apply,Kernel.map_apply _ resolvedPole_measurable,Kernel.comap_apply,
    Kernel.withDensity_apply _ MM,lintegral_map Gm resolvedPole_measurable,
    lintegral_withDensity_eq_lintegral_mul _ M Fm]
  rfl

theorem actual_mixed_mass_inverse_moment_is_pair_slope (S : SpectralPort ι) (x a b δ : ℝ)
    (X : 0≤x) (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) :
    (mixedExposureShearMeasure S x a b δ X D G).inverseMoment 1 =
      ∫ p,measuredMassPairMomentumSlope p ∂trueLoadedPairMassExposure S x a b := by
  let ν := trueLoadedResolvedExposure S x a b
  let μ := trueLoadedPairMassExposure S x a b
  have F : ν=μ.prod parameterMeasure := true_resolved_exposure_factors S x a b X
  let _ := parameter_probability
  let _ : IsFiniteMeasure μ := by
    unfold μ trueLoadedPairMassExposure
    exact Measure.isFiniteMeasure_map _ _
  have P : ∀ᵐ p ∂μ,p∈Ici δ ×ˢ Ici δ := true_loaded_pair_mass_gap S x a b δ X G
  have GAP : ∀ᵐ q ∂ν,q.1∈Ici δ ×ˢ Ici δ ∧ q.2∈Ioo (0:ℝ) 1 := by
    rw [F]
    apply (Measure.ae_prod_iff_ae_ae
      (((measurableSet_Ici.prod measurableSet_Ici).preimage measurable_fst).inter
        (measurableSet_Ioo.preimage measurable_snd))).2
    filter_upwards [P] with p A
    filter_upwards [parameter_ae] with u B
    exact ⟨A,B⟩
  let f : ResolvedPair→ℝ := fun q=>parameterFraction q.2*((massSquaredMix q)⁻¹)^2
  have MF : Measurable f := by unfold f parameterFraction massSquaredMix mix; fun_prop
  have K {q : ResolvedPair} (Q : q.1∈Ici δ ×ˢ Ici δ ∧ q.2∈Ioo (0:ℝ) 1) :
      δ≤massSquaredMix q ∧ 0<parameterFraction q.2 ∧ parameterFraction q.2≤1/4 := by
    refine ⟨?_,mul_pos Q.2.1 (sub_pos.2 Q.2.2),?_⟩
    · unfold massSquaredMix mix
      have A : 0≤1-q.2 := sub_nonneg.2 Q.2.2.le
      have B := mul_le_mul_of_nonneg_left Q.1.1 A
      have C := mul_le_mul_of_nonneg_left Q.1.2 Q.2.1.le
      nlinarith only [B,C]
    · unfold parameterFraction
      nlinarith [sq_nonneg (q.2-1/2)]
  have I : Integrable f (μ.prod parameterMeasure) := by
    let _ : IsFiniteMeasure (μ.prod parameterMeasure) := inferInstance
    refine (integrable_const ((δ⁻¹)^2/4)).mono' MF.aestronglyMeasurable ?_
    rw [←F]
    filter_upwards [GAP] with q Q
    obtain ⟨l,s,t⟩ := K Q
    unfold f
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg s.le (sq_nonneg _))]
    have E := pow_le_pow_left₀ (inv_nonneg.2 (D.trans_le l).le) (inv_anti₀ D l) 2
    exact (mul_le_mul t E (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  have M := boundedPairDensity_measurable δ
  unfold PositiveShearMeasure.inverseMoment
  simp only [pow_one]
  rw [actual_mixed_resolved_pushforward_eq S x a b δ X D G,
    integral_map resolvedPole_measurable.aemeasurable measurable_inv.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul M (.of_forall fun q=>ENNReal.ofReal_lt_top)]
  have E : (fun q : ResolvedPair=>(boundedPairDensity δ q).toReal • (resolvedPole q)⁻¹)=ᵐ[ν] f := by
    filter_upwards [GAP] with q Q
    obtain ⟨l,s,_⟩ := K Q
    unfold f boundedPairDensity resolvedPole
    rw [max_eq_right l,ENNReal.toReal_ofReal (inv_nonneg.2 (D.trans_le l).le),
      smul_eq_mul,inv_div,div_eq_mul_inv]
    ring
  change (∫ q,(boundedPairDensity δ q).toReal • (resolvedPole q)⁻¹ ∂ν)=_
  rw [integral_congr_ae E,F,integral_prod _ I]
  rfl

/-- The source's γ inequality now refers to the first inverse moment
of its true moving-pair positive law, and to the actual guide derivative.
The physical existence of the extra scalar channel remains separate. -/
theorem actual_mixed_absolute_gamma_vs_guide_offset (S : SpectralPort ι) (M x a b δ : ℝ)
    (M0 : 0<M) (X : 0≤x) (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) :
    let μ := trueLoadedPairMassExposure S x a b
    let P := mixedExposureShearMeasure S x a b δ X D G
    let γ := -(commutingCM M)*P.inverseMoment 1/2
    let offset := deriv (trueLoadedCommonOffsetGuide S M x a b) 0/12
    offset ≤ γ ∧ (0 < μ {p | p.1 ≠ p.2} → offset < γ) := by
  intro μ P γ offset
  have A := actual_true_load_exposure_mixing_slope S M x a b δ M0 X D G
  have E : γ= -(commutingCM M/2)*(∫ p,measuredMassPairMomentumSlope p ∂μ) := by
    unfold γ P μ
    rw [actual_mixed_mass_inverse_moment_is_pair_slope]
    ring
  rw [E]
  unfold offset
  rw [true_loaded_common_offset_derivative S M x a b δ X D G]
  exact A

#print axioms actual_mixed_resolved_pushforward_eq
#print axioms actual_mixed_mass_inverse_moment_is_pair_slope
#print axioms actual_mixed_absolute_gamma_vs_guide_offset
end
end SAQG.Full.Dynamics
