import Dynamics.MixedPairMeasure
import Dynamics.ShearCommutingVelocity
import Dynamics.LoadedPair

/-! §15.2 and §15.4 on the actual commuting diagonal control. Every
physical level contributes its real unnormalized load rectangle in
the same positive spectral pushforward. The frequency assignment is
an explicit physical choice. -/
namespace SAQG.Full.Dynamics
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section
set_option maxHeartbeats 530000

variable {ι : Type*} [Fintype ι]

def commutingControlMass (m : ι→ℝ) (x : ℝ) (i : ι) (q : ℝ×ℝ) : ℝ :=
  m i+x+q.1+q.2

def commutingControlMatrix (m : ι→ℝ) [DecidableEq ι] (x : ℝ) (q : ℝ×ℝ) :
    Matrix ι ι ℝ := Matrix.diagonal (fun i => commutingControlMass m x i q)

omit [Fintype ι] in
theorem commuting_control_literal_diagonal [DecidableEq ι] (m : ι→ℝ) (x : ℝ) (q : ℝ×ℝ) :
    commutingControlMatrix m x q=Matrix.diagonal m+(x+q.1+q.2)•(1:Matrix ι ι ℝ) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [commutingControlMatrix,commutingControlMass,add_assoc]
  · simp [commutingControlMatrix,Matrix.diagonal,h]

def commutingCM (M : ℝ) : ℝ := M/(32*Real.pi^2)

def commutingGuideF (m : ι→ℝ) (M x a b : ℝ) : ℝ :=
  commutingCM M*∑ i, ∫ q, (commutingControlMass m x i q)⁻¹ ∂exposureMeasure a b

def commutingGuideJ (m : ι→ℝ) (x a b : ℝ) : ℝ :=
  (1/(8*Real.pi))*∑ i, ∫ q, (commutingControlMass m x i q)⁻¹ ∂exposureMeasure a b

theorem commuting_guide_normalization (m : ι→ℝ) (M x a b : ℝ) :
    commutingGuideF m M x a b=M/(4*Real.pi)*commutingGuideJ m x a b := by
  unfold commutingGuideF commutingGuideJ commutingCM
  field_simp [Real.pi_ne_zero]
  ring

abbrev CommutingSample := (ℝ×ℝ)×ℝ

def commutingSamples (a b : ℝ) : Measure CommutingSample :=
  (exposureMeasure a b).prod parameterMeasure

private instance commutingExposureFinite (a b : ℝ) : IsFiniteMeasure (exposureMeasure a b) := by
  unfold exposureMeasure
  infer_instance

private instance commutingParameterFinite : IsFiniteMeasure parameterMeasure := by
  unfold parameterMeasure
  infer_instance

private instance commutingSamplesFinite (a b : ℝ) : IsFiniteMeasure (commutingSamples a b) := by
  unfold commutingSamples exposureMeasure parameterMeasure
  infer_instance

theorem commuting_samples_ae (a b : ℝ) :
    ∀ᵐ q ∂commutingSamples a b,
      q.1.1∈Ioc 0 a ∧ q.1.2∈Ioc 0 b ∧ q.2∈Ioo 0 1 := by
  have S : MeasurableSet {q : CommutingSample | q.1.1∈Ioc 0 a ∧ q.1.2∈Ioc 0 b ∧ q.2∈Ioo 0 1} := by
    have E : {q : CommutingSample | q.1.1∈Ioc 0 a ∧ q.1.2∈Ioc 0 b ∧ q.2∈Ioo 0 1} =
        (Ioc (0:ℝ) a ×ˢ Ioc (0:ℝ) b) ×ˢ Ioo (0:ℝ) 1 := by
      ext q
      simp only [Set.mem_ofPred_eq,Set.mem_prod,and_assoc]
    rw [E]
    exact (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioo
  unfold commutingSamples
  apply (Measure.ae_prod_iff_ae_ae S).2
  filter_upwards [exposure_support_inner a b] with q hq
  filter_upwards [parameter_ae] with u hu
  exact ⟨hq.1,hq.2,hu⟩

omit [Fintype ι] in
private theorem commuting_mass_floor (m : ι→ℝ) {x δ : ℝ} (i : ι) (hx : 0≤x)
    (hm : δ≤m i) {q : ℝ×ℝ} (H : 0≤q.1) (J : 0≤q.2) :
    δ≤commutingControlMass m x i q := by unfold commutingControlMass; linarith

def commutingShelledPole (m : ι→ℝ) (x : ℝ) (i : ι) (q : CommutingSample) : ℝ :=
  commutingControlMass m x i q.1/parameterFraction q.2

def commutingSampleDensity (m : ι→ℝ) (M x : ℝ) (i : ι) (q : CommutingSample) : ℝ≥0∞ :=
  ENNReal.ofReal (commutingCM M/commutingControlMass m x i q.1)

def commutingSingleMeasure (m : ι→ℝ) (M x a b : ℝ) (i : ι) : Measure ℝ :=
  ((commutingSamples a b).withDensity (commutingSampleDensity m M x i)).map (commutingShelledPole m x i)

omit [Fintype ι] in
private theorem commuting_single_finite (m : ι→ℝ) (M x a b δ : ℝ) (i : ι)
    (hM : 0≤M) (hx : 0≤x) (hd : 0<δ) (hm : δ≤m i) :
    IsFiniteMeasure (commutingSingleMeasure m M x a b i) := by
  have c : 0≤commutingCM M := by unfold commutingCM; positivity
  have E : ∀ᵐ q ∂commutingSamples a b, commutingSampleDensity m M x i q≤ENNReal.ofReal (commutingCM M/δ) := by
    filter_upwards [commuting_samples_ae a b] with q hq
    have H := commuting_mass_floor m i hx hm hq.1.1.le hq.2.1.1.le
    unfold commutingSampleDensity
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left c hd H)
  have Z : ∫⁻ q, commutingSampleDensity m M x i q ∂commutingSamples a b ≠ ∞ :=
    ((lintegral_mono_ae E).trans_lt (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne
  let _ := isFiniteMeasure_withDensity Z
  unfold commutingSingleMeasure
  exact ((commutingSamples a b).withDensity (commutingSampleDensity m M x i)).isFiniteMeasure_map _

omit [Fintype ι] in
private theorem commuting_single_floor (m : ι→ℝ) (M x a b δ : ℝ) (i : ι)
    (hx : 0≤x) (hd : 0<δ) (hm : δ≤m i) :
    ∀ᵐ s ∂commutingSingleMeasure m M x a b i, 4*δ≤s := by
  have hP : Measurable (commutingShelledPole m x i) := by unfold commutingShelledPole commutingControlMass parameterFraction; fun_prop
  rw [commutingSingleMeasure,ae_map_iff hP.aemeasurable
    (measurableSet_Ici : MeasurableSet (Ici (4*δ)))]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [commuting_samples_ae a b] with q hq
  have H := commuting_mass_floor m i hx hm hq.1.1.le hq.2.1.1.le
  have P : 0<parameterFraction q.2 := by unfold parameterFraction; exact mul_pos hq.2.2.1 (sub_pos.2 hq.2.2.2)
  apply (le_div_iff₀ P).2
  have L : parameterFraction q.2≤1/4 := by unfold parameterFraction; nlinarith [sq_nonneg (q.2-1/2)]
  exact (show 4*δ*parameterFraction q.2≤δ by nlinarith [mul_le_mul_of_nonneg_left L hd.le]).trans H

def commutingPhysicalShear (m : ι→ℝ) (M x a b δ : ℝ)
    (hM : 0≤M) (hx : 0≤x) (hd : 0<δ) (hm : ∀ i,δ≤m i) : PositiveShearMeasure where
  mu := ∑ i, commutingSingleMeasure m M x a b i
  finite := by
    classical
    refine ⟨?_⟩
    rw [← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    apply ENNReal.sum_lt_top.2
    intro i _
    let _ := commuting_single_finite m M x a b δ i hM hx hd (hm i)
    exact measure_lt_top _ _
  minGap := 4*δ
  gap_pos := by positivity
  gap := by
    rw [ae_finsetSum_measure_iff]
    exact fun i _ => commuting_single_floor m M x a b δ i hx hd (hm i)

omit [Fintype ι] in
private theorem commuting_component_integrable (m : ι→ℝ) (x a b δ z : ℝ) (i : ι)
    (hx : 0≤x) (hd : 0<δ) (hm : δ≤m i) (hz : 0≤z) :
    Integrable (fun q : CommutingSample =>
      (commutingControlMass m x i q.1+parameterFraction q.2*z)⁻¹) (commutingSamples a b) := by
  refine (integrable_const δ⁻¹).mono' (by unfold commutingControlMass parameterFraction; fun_prop) ?_
  filter_upwards [commuting_samples_ae a b] with q hq
  have H := commuting_mass_floor m i hx hm hq.1.1.le hq.2.1.1.le
  have P : 0<parameterFraction q.2 := by unfold parameterFraction; exact mul_pos hq.2.2.1 (sub_pos.2 hq.2.2.2)
  have J : δ≤commutingControlMass m x i q.1+parameterFraction q.2*z :=
    H.trans (le_add_of_nonneg_right (mul_nonneg P.le hz))
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.2 (hd.trans_le J))]
  exact inv_anti₀ hd J

omit [Fintype ι] in
private theorem commuting_component_response (m : ι→ℝ) (M x a b δ z : ℝ) (i : ι)
    (hM : 0≤M) (hx : 0≤x) (hd : 0<δ) (hm : δ≤m i) (hz : 0≤z) :
    (∫ s, s/(s+z) ∂commutingSingleMeasure m M x a b i)=
      commutingCM M*(∫ q : CommutingSample,
        (commutingControlMass m x i q.1+parameterFraction q.2*z)⁻¹ ∂commutingSamples a b) := by
  have hMap : Measurable (commutingShelledPole m x i) := by unfold commutingShelledPole commutingControlMass parameterFraction; fun_prop
  have hD : Measurable (commutingSampleDensity m M x i) := by unfold commutingSampleDensity commutingControlMass; fun_prop
  have hR : Measurable (fun s : ℝ => s/(s+z)) := by fun_prop
  rw [commutingSingleMeasure,integral_map hMap.aemeasurable hR.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hD
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [commuting_samples_ae a b] with q hq
  let y := commutingControlMass m x i q.1
  let u := parameterFraction q.2
  have Y : 0<y := hd.trans_le (commuting_mass_floor m i hx hm hq.1.1.le hq.2.1.1.le)
  have U : 0<u := by unfold u parameterFraction; exact mul_pos hq.2.2.1 (sub_pos.2 hq.2.2.2)
  have Hp : 0≤commutingCM M := by unfold commutingCM; positivity
  change (ENNReal.ofReal (commutingCM M/y)).toReal • ((y/u)/(y/u+z)) = commutingCM M*(y+u*z)⁻¹
  rw [ENNReal.toReal_ofReal (div_nonneg Hp Y.le),smul_eq_mul]
  field_simp [Y.ne',U.ne',show (y/u+z)≠0 by positivity,show (y+u*z)≠0 by positivity]

theorem commuting_physical_transfer (m : ι→ℝ) (M x a b δ z : ℝ)
    (hM : 0≤M) (hx : 0≤x) (hd : 0<δ) (hm : ∀ i,δ≤m i) (hz : 0≤z) :
    (commutingPhysicalShear m M x a b δ hM hx hd hm).response z =
      ∫ u, commutingGuideF m M (x+parameterFraction u*z) a b ∂parameterMeasure := by
  classical
  unfold PositiveShearMeasure.response
  change (∫ s, s/(s+z) ∂(∑ i, commutingSingleMeasure m M x a b i))=_
  have H (i : ι) : Integrable (fun s => s/(s+z)) (commutingSingleMeasure m M x a b i) :=
    positive_shear_response_integrable
      (⟨_,commuting_single_finite m M x a b δ i hM hx hd (hm i),4*δ,by positivity,
        commuting_single_floor m M x a b δ i hx hd (hm i)⟩ : PositiveShearMeasure) z hz
  rw [integral_finsetSum_measure (fun i _ => H i)]
  have C (i : ι) := commuting_component_response m M x a b δ z i hM hx hd (hm i) hz
  simp_rw [C]
  rw [← Finset.mul_sum]
  unfold commutingGuideF
  rw [integral_const_mul]
  congr 1
  have I (i : ι) :
      Integrable (fun u => ∫ q, (commutingControlMass m (x+parameterFraction u*z) i q)⁻¹ ∂exposureMeasure a b)
        parameterMeasure := by
    have J := commuting_component_integrable m x a b δ z i hx hd (hm i) hz
    have Q := J.swap.integral_prod_left
    apply Q.congr
    exact Eventually.of_forall fun u => integral_congr_ae (Eventually.of_forall fun q => by
      change (commutingControlMass m x i q+parameterFraction u*z)⁻¹=
        (commutingControlMass m (x+parameterFraction u*z) i q)⁻¹
      congr 1
      unfold commutingControlMass
      ring)
  rw [integral_finsetSum Finset.univ (fun i _ => I i)]
  apply Finset.sum_congr rfl
  intro i _
  have J := commuting_component_integrable m x a b δ z i hx hd (hm i) hz
  rw [commutingSamples,integral_prod_symm _ J]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => integral_congr_ae (Eventually.of_forall fun q => by
    unfold commutingControlMass
    ring)

omit [Fintype ι] in
private theorem commuting_test_component_integrable (m : ι→ℝ) (x a b δ : ℝ) (i : ι)
    (hx : 0≤x) (hd : 0<δ) (hm : δ≤m i) (g : ℝ→ℝ) (G : ℝ)
    (gM : Measurable g) (gB : ∀ s, ‖g s‖≤G) :
    Integrable (fun q : CommutingSample => g (commutingShelledPole m x i q)/commutingControlMass m x i q.1)
      (commutingSamples a b) := by
  have hP : Measurable (commutingShelledPole m x i) := by
    unfold commutingShelledPole commutingControlMass parameterFraction
    fun_prop
  refine (integrable_const (G/δ)).mono' ((gM.comp hP).div (by unfold commutingControlMass; fun_prop)).aestronglyMeasurable ?_
  filter_upwards [commuting_samples_ae a b] with q H
  have Y := commuting_mass_floor m i hx hm H.1.1.le H.2.1.1.le
  have y := hd.trans_le Y
  rw [norm_div,Real.norm_eq_abs (commutingControlMass m x i q.1),abs_of_pos y]
  exact (div_le_div_of_nonneg_right (gB _) y.le).trans (div_le_div_of_nonneg_left ((norm_nonneg _).trans (gB 0)) hd Y)

/-- The actual bounded-test identity of dsp:push. In particular the
positive-measure construction above is the pushforward of the real
unbounded-frequency vacuum Hessian, not another fit to F(z). -/
theorem commuting_actual_hessian_pushforward (m : ι→ℝ) (M x a b δ : ℝ)
    (hM : 0≤M) (hx : 0≤x) (hd : 0<δ) (hm : ∀ i,δ≤m i)
    (g : ℝ→ℝ) (G : ℝ) (gM : Measurable g) (gB : ∀ s, ‖g s‖≤G) :
    (∫ s, g s ∂(commutingPhysicalShear m M x a b δ hM hx hd hm).mu) =
      (M/(4*Real.pi))*∑ i, ∫ q,
        (∫ k : ℝ, (g (4*(commutingEnergy (commutingControlMass m x i q) k)^2)/
          (8*(commutingEnergy (commutingControlMass m x i q) k)^3))/(2*Real.pi)) ∂exposureMeasure a b := by
  classical
  change (∫ s, g s ∂(∑ i, commutingSingleMeasure m M x a b i))=_
  have I (i : ι) : Integrable g (commutingSingleMeasure m M x a b i) := by
    let _ := commuting_single_finite m M x a b δ i hM hx hd (hm i)
    exact Integrable.of_bound gM.aestronglyMeasurable G (Eventually.of_forall gB)
  rw [integral_finsetSum_measure (fun i _ => I i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hP : Measurable (commutingShelledPole m x i) := by unfold commutingShelledPole commutingControlMass parameterFraction; fun_prop
  have hD : Measurable (commutingSampleDensity m M x i) := by unfold commutingSampleDensity commutingControlMass; fun_prop
  have J := commuting_test_component_integrable m x a b δ i hx hd (hm i) g G gM gB
  rw [commutingSingleMeasure,integral_map hP.aemeasurable gM.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hD
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have E : (∫ q : CommutingSample, (commutingSampleDensity m M x i q).toReal • g (commutingShelledPole m x i q)
      ∂commutingSamples a b)=commutingCM M*
        (∫ q : CommutingSample,g (commutingShelledPole m x i q)/commutingControlMass m x i q.1
          ∂commutingSamples a b) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [commuting_samples_ae a b] with q H
    have A := hd.trans_le (commuting_mass_floor m i hx (hm i) H.1.1.le H.2.1.1.le)
    have M0 : 0≤commutingCM M := by unfold commutingCM; positivity
    rw [commutingSampleDensity,ENNReal.toReal_ofReal (div_nonneg M0 A.le),smul_eq_mul]
    ring
  rw [E,commutingSamples,integral_prod _ J,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [exposure_support_inner a b] with q H
  have Y := hd.trans_le (commuting_mass_floor m i hx (hm i) H.1.1.le H.2.1.le)
  have R := commuting_resolved_hessian_nonlinear_frequency Y M g
  rw [restrict_Ioo_eq_restrict_Ioc] at R
  exact R.symm

#print axioms commuting_control_literal_diagonal
#print axioms commuting_physical_transfer
#print axioms commuting_actual_hessian_pushforward
end
end SAQG.Full.Dynamics
