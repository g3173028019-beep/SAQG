import Dynamics.RingOriginalNullExtension
import Dynamics.RingRigidNullImage
import Dynamics.RingWeakQuartet

/-! The rigid calculation on the original resolved-pair measure.
The degenerate pair occurs conditionally at every load, not by
keeping an artificial proper mass constant across the exposure. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum
open scoped MeasureTheory Topology
namespace SAQG.Full.Dynamics
set_option maxHeartbeats 1200000
local instance : SFinite ringTime := by unfold ringTime; infer_instance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem physicalPair_measure_pushforward (S : SpectralPort ι) (x a b : ℝ) :
    (ringPhysicalPairMeasure S x a b).map massSquaredMix = axialGapMeasure S x a b := by
  unfold ringPhysicalPairMeasure axialGapMeasure
  rw [Measure.map_comp _ _ massSquaredMix_measurable]
  congr 1
  ext q T hT
  unfold axialExposureGapKernel axialGapKernel ringPhysicalPairKernel
  rw [Kernel.map_apply _ massSquaredMix_measurable,Kernel.comap_apply,Kernel.comap_apply,
    Kernel.map_apply _ massSquaredMix_measurable]

private theorem rigid_image_norm_bound (m δ θ l u t : ℝ) (h w : ℤ)
    (_hd : 0 < δ) (hm : δ ≤ m) (ht : 0 < t) :
    ‖ringPairImageTime m θ l u h w t‖ ≤ Real.exp (-δ*t) := by
  have hr : 0 ≤ ringRadius w l t := by unfold ringRadius; positivity
  have he1 : Real.exp (-m*t) ≤ Real.exp (-δ*t) := by
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_right (neg_le_neg hm) ht.le
  have he2 : Real.exp (-ringRadius w l t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hr)
  unfold ringPairImageTime
  rw [norm_mul,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs (Real.cos _)]
  calc
    _ ≤ Real.exp (-m*t)*Real.exp (-ringRadius w l t) :=
      mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    _ ≤ Real.exp (-δ*t)*1 :=
      mul_le_mul he1 he2 (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := mul_one _

theorem original_null_zero_image_line_density (S : SpectralPort ι)
    (x a b δ l θ : ℝ) (h : ℤ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    (∫ q, ∫ t, ringPairImageTime (massSquaredMix q) θ l q.2 h 0 t ∂ringTime
      ∂ringPhysicalPairMeasure S x a b) =
    (8*Real.pi)*infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hd hg) := by
  let μ := ringPhysicalPairMeasure S x a b
  let A := fun t (q : ResolvedPair) => Real.exp (-(massSquaredMix q)*t)
  let E := fun t : ℝ => Real.exp (-δ*t)
  have hE : Integrable E ringTime :=
    integrableOn_exp_mul_Ioi (a:= -δ) (neg_lt_zero.mpr hd) 0
  have hAm : Measurable (fun q : ℝ × ResolvedPair => A q.1 q.2) := by
    exact (((massSquaredMix_measurable.comp measurable_snd).neg).mul measurable_fst).exp
  have hi : Integrable (fun q : ℝ × ResolvedPair => A q.1 q.2) (ringTime.prod μ) := by
    have hb' : Integrable (fun q : ℝ × ResolvedPair => E q.1) (ringTime.prod μ) :=
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hE).comp_fst μ)
    apply hb'.mono' hAm.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hAm.norm (by unfold E; fun_prop))).2
    filter_upwards [ringTime_ae] with t ht
    filter_upwards [ring_physical_pair_mass_gap S x a b δ hg] with q hq
    change ‖Real.exp (-(massSquaredMix q)*t)‖ ≤ Real.exp (-δ*t)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hq) ht.le)
  have he (q : ResolvedPair) (t : ℝ) : ringPairImageTime (massSquaredMix q) θ l q.2 h 0 t = A t q := by
    simp [ringPairImageTime,ringRadius,A]
  simp_rw [he]
  change (∫ q, ∫ t, A t q ∂ringTime ∂μ) = _
  rw [← integral_integral_swap hi]
  unfold infiniteRingDensity
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity : 8*Real.pi ≠ 0),one_mul]
  apply integral_congr_ae
  filter_upwards with t
  change (∫ q, A t q ∂μ) = axialHeat S x a b t
  have H : Measurable (fun m : ℝ => Real.exp (-t*m)) := by fun_prop
  rw [axialHeat,← physicalPair_measure_pushforward,
    integral_map massSquaredMix_measurable.aemeasurable H.aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall (fun q => congrArg Real.exp (by ring))

variable [Unique ι]

private theorem single_level_law_dirac (S : SpectralPort ι) (B : ℝ) (c : LoadRange B) :
    loadedLevelLaw S B c = Measure.dirac (S.mass (default:ι)^2+c.val) := by
  let P := loadedPort S c.val c.property.1
  have hp : P.p (default:ι) = 1 := by
    simpa only [Finset.univ_unique,Finset.sum_singleton] using P.p_unit
  unfold loadedLevelLaw
  rw [Finset.univ_unique,Finset.sum_singleton,singleLoadedEigenSq S c.val c.property.1]
  change ENNReal.ofReal (P.p (default:ι)) • _ = _
  rw [hp,ENNReal.ofReal_one,one_smul]

private theorem single_pair_parameter_pushforward (S : SpectralPort ι) (B : ℝ) (c : LoadRange B) :
    pairSamplingKernel S B c =
      parameterMeasure.map (Prod.mk (S.mass (default:ι)^2+c.val,S.mass (default:ι)^2+c.val)) := by
  have := loadedLevelLaw_probability S B c
  have := parameter_probability
  unfold pairSamplingKernel
  rw [Kernel.prod_apply,Kernel.prod_apply,Kernel.const_apply]
  change ((loadedLevelLaw S B c).prod (loadedLevelLaw S B c)).prod parameterMeasure = _
  rw [single_level_law_dirac, Measure.dirac_prod_dirac,Measure.dirac_prod]

private theorem rigid_parameter_image_equals (m θ l : ℝ) (h w : ℤ)
    (hm : 0 < m) (hθ : θ=0 ∨ θ=Real.pi) :
    (∫ u, ∫ t, ringPairImageTime m θ l u h w t ∂ringTime ∂parameterMeasure) =
      ringRigidNullImage m l θ h w := by
  let A := fun t u => ringPairImageTime m θ l u h w t
  let E := fun t : ℝ => Real.exp (-m*t)
  have hE : Integrable E ringTime :=
    integrableOn_exp_mul_Ioi (a:= -m) (neg_lt_zero.mpr hm) 0
  have := parameter_probability
  have hAm : Measurable (fun q : ℝ × ℝ => A q.1 q.2) := by
    unfold A ringPairImageTime ringRadius
    fun_prop
  have hi : Integrable (fun q : ℝ × ℝ => A q.1 q.2) (ringTime.prod parameterMeasure) := by
    have hb' : Integrable (fun q : ℝ×ℝ => E q.1) (ringTime.prod parameterMeasure) :=
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hE).comp_fst parameterMeasure)
    apply hb'.mono' hAm.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hAm.norm (by unfold E; fun_prop))).2
    filter_upwards [ringTime_ae] with t ht
    exact Filter.Eventually.of_forall (fun u => rigid_image_norm_bound m m θ l u t h w hm le_rfl ht)
  change (∫ u, ∫ t, A t u ∂ringTime ∂parameterMeasure) = _
  rw [← integral_integral_swap hi]
  unfold ringRigidNullImage
  have hz : Real.sin ((w:ℝ)*θ) = 0 := by
    rcases hθ with rfl | rfl
    · simp
    · exact Real.sin_int_mul_pi _
  apply integral_congr_ae
  filter_upwards with t
  unfold parameterMeasure
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  simp only [A,ringPairImageTime,windingPairWeight,mixedWindingMass]
  rw [Real.cos_add,hz,zero_mul,sub_zero,
    show u*m+(1-u)*m+u*(1-u)*0=m by ring,
    show 2*Real.pi*((w*h:ℤ):ℝ)*u = ((w*h:ℤ):ℝ)*(2*Real.pi)*u by ring]
  rw [show -t*m = -m*t by ring]
  ring

theorem original_rigid_nonzero_windings_vanish (S : SpectralPort ι)
    (x a b θ l δ : ℝ) (h w : ℤ) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hθ : θ=0 ∨ θ=Real.pi)
    (hh : h ≠ 0) (hw : w ≠ 0) :
    (∫ q, ∫ t, ringPairImageTime (massSquaredMix q) θ l q.2 h w t ∂ringTime
      ∂ringPhysicalPairMeasure S x a b) = 0 := by
  let μ := exposureMeasure a b
  let κ := ringPhysicalPairKernel S x a b
  let A := fun (q : ResolvedPair) t => ringPairImageTime (massSquaredMix q) θ l q.2 h w t
  let F := fun q => ∫ t, A q t ∂ringTime
  let E := fun t : ℝ => Real.exp (-δ*t)
  have hE : Integrable E ringTime :=
    integrableOn_exp_mul_Ioi (a:= -δ) (neg_lt_zero.mpr hd) 0
  have hAm : Measurable (fun q : ResolvedPair×ℝ => A q.1 q.2) := by
    have hm : Measurable (fun q : ResolvedPair×ℝ => massSquaredMix q.1) :=
      massSquaredMix_measurable.comp measurable_fst
    unfold A ringPairImageTime ringRadius
    fun_prop
  have hFm : Measurable F := hAm.stronglyMeasurable.integral_prod_right'.measurable
  have hB (q : ResolvedPair) (hq : δ ≤ massSquaredMix q) : ‖F q‖ ≤ ∫ t, E t ∂ringTime := by
    have hm : Measurable (A q) := by unfold A ringPairImageTime ringRadius; fun_prop
    have hb : ∀ᵐ t ∂ringTime, ‖A q t‖ ≤ E t := ringTime_ae.mono
      (fun t ht => rigid_image_norm_bound (massSquaredMix q) δ θ l q.2 t h w hd hq ht)
    have hI : Integrable (A q) ringTime := hE.mono' hm.aestronglyMeasurable hb
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hI.norm hE hb)
  have hF : Integrable F (κ ∘ₘ μ) := by
    change Integrable F (ringPhysicalPairMeasure S x a b)
    exact (integrable_const _).mono' hFm.aestronglyMeasurable
      ((ring_physical_pair_mass_gap S x a b δ hg).mono hB)
  change (∫ q, F q ∂(κ ∘ₘ μ)) = _
  have he : (∫ q, F q ∂(κ ∘ₘ μ)) = ∫ r, ∫ q, F q ∂κ r ∂μ := by
    rw [Measure.comp_eq_comp_const_apply] at hF ⊢
    rw [Kernel.integral_comp hF,Kernel.const_apply]
  rw [he]
  trans ∫ r, (0:ℝ) ∂μ
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun r => by
      let B := max 0 (x+a+b)
      let c := clippedLoad x B (le_max_left _ _) r
      let m := S.mass (default:ι)^2+c.val
      have hm : 0 < m := add_pos_of_pos_of_nonneg (pow_pos (S.positive _) _) c.property.1
      change (∫ q, F q ∂κ r) = (0:ℝ)
      unfold κ ringPhysicalPairKernel
      rw [Kernel.comap_apply]
      change (∫ q, F q ∂pairSamplingKernel S B c) = 0
      rw [single_pair_parameter_pushforward]
      have hf : Measurable (Prod.mk (m,m) : ℝ → ResolvedPair) := by fun_prop
      change (∫ q, F q ∂parameterMeasure.map (Prod.mk (m,m))) = 0
      rw [integral_map hf.aemeasurable hFm.aestronglyMeasurable]
      have e (u : ℝ) : massSquaredMix ((m,m),u) = m := by unfold massSquaredMix mix; ring
      change (∫ u, ∫ t, ringPairImageTime (massSquaredMix ((m,m),u)) θ l u h w t ∂ringTime
        ∂parameterMeasure) = 0
      simp_rw [e]
      rw [rigid_parameter_image_equals m θ l h w hm hθ,
        ring_rigid_null_winding_zero m l θ h w hh hw])
  · exact integral_zero _ _

theorem original_rigid_null_hasSlope_infinite (S : SpectralPort ι)
    (M x a b θ l δ : ℝ) (h : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hl : 0 < l) (hg : ∀ i, δ ≤ S.mass i^2)
    (hθ : θ=0 ∨ θ=Real.pi) (hh : h ≠ 0) :
    let P := loadedAxialHeat S x a b δ ha hb hd hg
    HasDerivAt (fun z => z*ringLoadedImageQuotient S M x a b θ l h z)
      (M/(4*Real.pi)*infiniteRingDensity P) 0 := by
  intro P
  have H := (ring_original_image_extension_null_value_and_slope S M x a b θ l δ h hd hl hg).2
  let G := fun w : ℤ => ∫ q, ∫ t, ringPairImageTime (massSquaredMix q) θ l q.2 h w t
    ∂ringTime ∂ringPhysicalPairMeasure S x a b
  have he (w : ℤ) : G w = if w=0 then (8*Real.pi)*infiniteRingDensity P else 0 := by
    by_cases hw : w=0
    · rw [ite_eq_left hw,hw]
      exact original_null_zero_image_line_density S x a b δ l θ h ha hb hd hg
    · rw [ite_eq_right hw]
      exact original_rigid_nonzero_windings_vanish S x a b θ l δ h w hd hg hθ hh hw
  have hsum : (∑' w, G w) = (8*Real.pi)*infiniteRingDensity P := by simp_rw [he]; simp
  change HasDerivAt (fun z => z*ringLoadedImageQuotient S M x a b θ l h z)
    ((M/(32*Real.pi^2)) * ∑' w, G w) 0 at H
  rw [hsum,show M/(32*Real.pi^2)*((8*Real.pi)*infiniteRingDensity P) =
    M/(4*Real.pi)*infiniteRingDensity P by field_simp [Real.pi_ne_zero]; ring] at H
  exact H

#print axioms physicalPair_measure_pushforward
#print axioms original_rigid_nonzero_windings_vanish
#print axioms original_rigid_null_hasSlope_infinite
end SAQG.Full.Dynamics
