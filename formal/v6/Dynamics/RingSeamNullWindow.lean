import Dynamics.RingRigidPhysicalNull
import Dynamics.RingSeamMeasuredWeights

/-! The exact Feynman-fraction marginal of the same physical pair
exposure makes the rigid reference phase average zero before the
mass-window estimate. Only the already used mixed-gap tail is needed. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum
open scoped ENNReal 
namespace SAQG.Full.Dynamics
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem physicalPair_parameter_pushforward (S : SpectralPort ι) (x a b : ℝ) :
    (ringPhysicalPairMeasure S x a b).map Prod.snd =
      ((exposureMeasure a b) univ) • parameterMeasure := by
  let κ := ringPhysicalPairKernel S x a b
  let μ := exposureMeasure a b
  have hκ : ∀ c T, MeasurableSet T → κ c (Prod.snd ⁻¹' T) = parameterMeasure T := by
    intro c T hT
    let B := max 0 (x+a+b)
    let r := clippedLoad x B (le_max_left _ _) c
    change ringPhysicalPairKernel S x a b c _ = _
    unfold ringPhysicalPairKernel
    rw [Kernel.comap_apply]
    change pairSamplingKernel S B r (Prod.snd ⁻¹' T) = _
    have := parameter_probability
    have := loadedLevelLaw_probability S B r
    unfold pairSamplingKernel
    rw [Kernel.prod_apply,Kernel.prod_apply,Kernel.const_apply,
      show (Prod.snd ⁻¹' T : Set ResolvedPair) = univ ×ˢ T by ext z; simp,
      Measure.prod_prod]
    change ((loadedLevelLaw S B r).prod (loadedLevelLaw S B r)) univ * parameterMeasure T = _
    rw [measure_univ,one_mul]
  ext T hT
  change ((κ ∘ₘ μ).map Prod.snd) T = (μ univ • parameterMeasure) T
  rw [Measure.map_apply measurable_snd hT,
    Measure.bind_apply (measurable_snd hT) κ.aemeasurable,
    lintegral_congr (fun c => hκ c T hT),lintegral_const,smul_apply,smul_eq_mul,mul_comm]

private theorem physical_exposure_real_mass (S : SpectralPort ι)
    (x a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (ringPhysicalPairMeasure S x a b).real univ = a*b := by
  have H := congrArg (fun μ : Measure ℝ => μ.real univ)
    (physicalPair_measure_pushforward S x a b)
  simpa only [measureReal_def,Measure.map_apply massSquaredMix_measurable MeasurableSet.univ,
    preimage_univ,axialGapMeasure_mass,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal hb.le] using H

private theorem null_exp_gap (t y s δ : ℝ) (ht : 0 ≤ t) (hy : δ ≤ y) (hs : δ ≤ s) :
    ‖Real.exp (-t*y)-Real.exp (-t*s)‖ ≤ (t*|y-s|)*Real.exp (-t*δ) := by
  rw [Real.norm_eq_abs]
  wlog h : s ≤ y generalizing y s
  · rw [abs_sub_comm (Real.exp _),abs_sub_comm y]
    exact this s y hs hy (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 h)]
  rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 (by
    nlinarith [mul_nonneg ht (sub_nonneg.2 h)])))]
  rw [show -t*y = -t*s+(-(t*(y-s))) by ring,Real.exp_add]
  calc
    _ = Real.exp (-t*s)*(1-Real.exp (-(t*(y-s)))) := by ring
    _ ≤ Real.exp (-t*s)*(t*(y-s)) := by
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(t*(y-s)))])
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
        nlinarith [mul_nonneg ht (sub_nonneg.2 hs)])) (by positivity)

private theorem null_exp_tail (t y s δ : ℝ) (ht : 0 ≤ t) (hy : δ ≤ y) (hs : δ ≤ s) :
    ‖Real.exp (-t*y)-Real.exp (-t*s)‖ ≤ 2*Real.exp (-t*δ) := by
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,two_mul]
  exact add_le_add (Real.exp_le_exp.2 (by nlinarith [mul_nonneg ht (sub_nonneg.2 hy)]))
    (Real.exp_le_exp.2 (by nlinarith [mul_nonneg ht (sub_nonneg.2 hs)]))

theorem original_mass_window_weighted_heat (S : SpectralPort ι)
    (x a b δ s d η t : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hs : δ ≤ s)
    (hd : 0 ≤ d) (hη : 0 ≤ η) (ht : 0 ≤ t) (hg : ∀ i, δ ≤ S.mass i^2)
    (hsmall : (axialGapMeasure S x a b).real {y | d < |y-s|} ≤ (a*b)*η)
    (φ : ResolvedPair → ℝ) (hφ : Measurable φ) (hp : ∀ q, ‖φ q‖ ≤ 1) :
    ‖∫ q, (Real.exp (-t*massSquaredMix q)-Real.exp (-t*s))*φ q
      ∂ringPhysicalPairMeasure S x a b‖ ≤
    (a*b)*(d*(2/δ)+2*η)*Real.exp (-(δ/2)*t) := by
  let μ := ringPhysicalPairMeasure S x a b
  let T := massSquaredMix ⁻¹' {y : ℝ | d < |y-s|}
  have hTm : MeasurableSet {y : ℝ | d < |y-s|} := measurableSet_lt measurable_const (by fun_prop)
  have hT : MeasurableSet T := massSquaredMix_measurable hTm
  have hμ : μ.real univ = a*b := physical_exposure_real_mass S x a b ha hb
  have htail : μ.real T ≤ (a*b)*η := by
    rw [← physicalPair_measure_pushforward S x a b,measureReal_def,
      Measure.map_apply massSquaredMix_measurable hTm] at hsmall
    exact hsmall
  let G := fun q : ResolvedPair => (Real.exp (-t*massSquaredMix q)-Real.exp (-t*s))*φ q
  let A := t*d*Real.exp (-t*δ)
  let B := 2*Real.exp (-t*δ)
  have hG : Measurable G := by
    unfold G
    exact (((measurable_const.mul massSquaredMix_measurable).exp).sub measurable_const).mul hφ
  have hGa : ∀ᵐ q ∂μ, ‖G q‖ ≤ A+T.indicator (fun _ => B) q := by
    filter_upwards [ring_physical_pair_mass_gap S x a b δ hg] with q hq
    have hq' : ‖G q‖ ≤ ‖Real.exp (-t*massSquaredMix q)-Real.exp (-t*s)‖ := by
      unfold G
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hp q)
    by_cases hqT : q ∈ T
    · rw [Set.indicator_of_mem hqT]
      exact hq'.trans ((null_exp_tail _ _ _ _ ht hq hs).trans
        (le_add_of_nonneg_left (by unfold A; positivity)))
    · rw [Set.indicator_of_notMem hqT,add_zero]
      have hn : |massSquaredMix q-s| ≤ d := le_of_not_gt hqT
      exact hq'.trans ((null_exp_gap _ _ _ _ ht hq hs).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn ht) (Real.exp_pos _).le))
  have hJ : Integrable (fun q => A+T.indicator (fun _ => B) q) μ :=
    (integrable_const A).add ((integrable_const B).indicator hT)
  have hI : Integrable G μ := hJ.mono' hG.aestronglyMeasurable hGa
  have he := mul_le_mul_of_nonneg_right (show δ*t/2 ≤ Real.exp (δ*t/2) by
        linarith [Real.add_one_le_exp (δ*t/2)]) (Real.exp_pos (-(δ*t/2))).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  have hfall : t*Real.exp (-(δ*t/2)) ≤ 2/δ := (le_div_iff₀ hδ).2 (by nlinarith)
  have hA : A ≤ (d*(2/δ))*Real.exp (-(δ/2)*t) := by
    unfold A
    rw [show -t*δ = -(δ*t/2)+ -(δ/2)*t by ring,Real.exp_add]
    calc
      _ = (d*(t*Real.exp (-(δ*t/2))))*Real.exp (-(δ/2)*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfall hd) (Real.exp_pos _).le
  have hB : η*B ≤ (2*η)*Real.exp (-(δ/2)*t) := by
    unfold B
    rw [← mul_assoc,mul_comm η 2]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hδ.le ht])) (by positivity)
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ q, A+T.indicator (fun _ => B) q ∂μ := integral_mono_ae hI.norm hJ hGa
    _ = (a*b)*A + μ.real T*B := by
      rw [integral_add (integrable_const A) ((integrable_const B).indicator hT),integral_indicator hT,
        integral_const,integral_const,hμ]
      simp only [smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
    _ ≤ (a*b)*(A+η*B) := by nlinarith [mul_le_mul_of_nonneg_right htail (show 0 ≤ B by unfold B; positivity)]
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left (add_le_add hA hB) (show 0 ≤ a*b by positivity)
      exact H.trans_eq (by ring)

theorem physical_phase_cosine_integral_zero (S : SpectralPort ι) (x a b : ℝ)
    (n : ℤ) (hn : n ≠ 0) :
    (∫ q, Real.cos ((n:ℝ)*(2*Real.pi)*q.2) ∂ringPhysicalPairMeasure S x a b) = 0 := by
  let φ : ℝ → ℝ := fun u => Real.cos ((n:ℝ)*(2*Real.pi)*u)
  have hφ : Measurable φ := by unfold φ; fun_prop
  change (∫ q, φ q.2 ∂ringPhysicalPairMeasure S x a b)=0
  rw [← integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable,
    physicalPair_parameter_pushforward,integral_smul_measure]
  have he : (∫ u, φ u ∂parameterMeasure)=0 := by
    unfold parameterMeasure
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    simpa [φ,windingPairWeight] using rigid_winding_null_vanishes 0 0 n hn
  rw [he,smul_zero]

#print axioms physicalPair_parameter_pushforward
#print axioms original_mass_window_weighted_heat
#print axioms physical_phase_cosine_integral_zero
end SAQG.Full.Dynamics
