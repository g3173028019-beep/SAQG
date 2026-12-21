import Dynamics.PressurePhaseMeasured
import Dynamics.Section16SpacelikeTaylor
import Dynamics.MixedPairMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The nonzero-shift rigid comparator is the original fixed held
rectangle with its actual Feynman parameter, not another fitted gap.
Its normalized coefficients use the genuine Lebesgue rectangle. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open Set MeasureTheory Section16SpacelikeTaylor PressureLineMoments ComplianceCone SAQG.Quantum
open scoped ENNReal
set_option maxHeartbeats 1450000

private theorem scaleUnitExposure (a : ℝ) (ha : 0<a) :
    Measure.map (a*·) feynmanExposure =
      ENNReal.ofReal a⁻¹ • volume.restrict (Ioc (0:ℝ) a) := by
  have H : (a*·) ⁻¹' Ioc (0:ℝ) a=Ioc (0:ℝ) 1 := by
    ext u
    change (0<a*u ∧ a*u≤a) ↔ 0<u ∧ u≤1
    have hAU : a*u≤a ↔ u≤1 := by
      simpa only [mul_one] using (mul_le_mul_iff_right₀ ha : a*u≤a*1 ↔ u≤1)
    rw [mul_pos_iff_of_pos_left ha,hAU]
  unfold feynmanExposure
  rw [← H,← Measure.restrict_map (measurable_const_mul a) measurableSet_Ioc,
    Real.map_volume_mul_left ha.ne',abs_of_pos (inv_pos.mpr ha),Measure.restrict_smul]

theorem actual_rectangular_pushforward (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Measure.map (Prod.map (a*·) (b*·)) normalizedRectExposure =
      ENNReal.ofReal ((a*b)⁻¹) • exposureMeasure a b := by
  unfold normalizedRectExposure exposureMeasure
  rw [← Measure.map_prod_map _ _ (measurable_const_mul a) (measurable_const_mul b),
    scaleUnitExposure a ha,scaleUnitExposure b hb,Measure.prod_smul_left,
    Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),mul_inv]

theorem literal_rectangular_scaling (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (g : ℝ×ℝ→ℝ) (hg : Measurable g) :
    (∫ q,g q ∂exposureMeasure a b) =
      a*b*(∫ q,g (a*q.1,b*q.2) ∂normalizedRectExposure) := by
  have hm : Measurable (Prod.map (a*·) (b*·)) :=
    (measurable_const_mul a).prodMap (measurable_const_mul b)
  have H := integral_map hm.aemeasurable hg.aestronglyMeasurable
    (μ:=normalizedRectExposure)
  rw [actual_rectangular_pushforward a b ha hb,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_nonneg ha.le hb.le)),smul_eq_mul] at H
  change (a*b)⁻¹ * (∫ x,g x ∂exposureMeasure a b) =
    ∫ x,g (a*x.1,b*x.2) ∂normalizedRectExposure at H
  rw [← H,← mul_assoc,mul_inv_cancel₀ (mul_ne_zero ha.ne' hb.ne'),one_mul]

def actualRigidRectangleGap (y a b : ℝ) : Measure ℝ :=
  (exposureMeasure a b).map (fun q => y+q.1+q.2)

private theorem rigidGap_measure_floor (y a b : ℝ) :
    ∀ᵐ s ∂actualRigidRectangleGap y a b,y≤s := by
  unfold actualRigidRectangleGap
  have hm : Measurable (fun q : ℝ×ℝ => y+q.1+q.2) := by fun_prop
  refine (ae_map_iff hm.aemeasurable measurableSet_Ici).2 ?_
  filter_upwards [exposure_support_inner a b] with q hq
  linarith [hq.1.1,hq.2.1]

theorem actual_rigid_rectangle_first_moments (y a b : ℝ) (ha : 0<a) (hb : 0<b) :
    let P := actualRigidRectangleGap y a b
    inverseGuideMoment P 1 0=a*b*actualPhaseOne y a b 1 ∧
      inverseGuideMoment P 2 0=a*b*actualPhaseTwo y a b 1 := by
  intro P
  have hm : Measurable (fun q : ℝ×ℝ => y+q.1+q.2) := by fun_prop
  have hM (k : ℕ) : Measurable (fun s : ℝ => (s⁻¹)^k) := by fun_prop
  have form (k : ℕ) :
      inverseGuideMoment P k 0=a*b*(∫ q,((y+shiftReadout a b q)⁻¹)^k ∂normalizedRectExposure) := by
    unfold P actualRigidRectangleGap inverseGuideMoment
    simp only [zero_add]
    rw [integral_map hm.aemeasurable (hM k).aestronglyMeasurable]
    change (∫ q,((y+q.1+q.2)⁻¹)^k ∂exposureMeasure a b)=_
    rw [literal_rectangular_scaling a b ha hb (fun q => ((y+q.1+q.2)⁻¹)^k) (by fun_prop)]
    congr 1
    apply integral_congr_ae (Filter.Eventually.of_forall _)
    intro q
    have E : y+a*q.1+b*q.2=y+shiftReadout a b q := by unfold shiftReadout; ring
    exact congrArg (fun v : ℝ => (v⁻¹)^k) E
  exact ⟨by simpa [actualPhaseOne] using form 1,by simpa [actualPhaseTwo] using form 2⟩

theorem actual_rigid_phase_measured_moment_ratio (y a b : ℝ) (hy : 0<y) (ha : 0<a) (hb : 0<b) :
    let P := actualRigidRectangleGap y a b
    let R := averagedResponse P
    R 0=a*b*actualPhaseOne y a b 1 ∧
    HasDerivAt R (-(a*b*actualPhaseTwo y a b 1)/6) 0 ∧
    -deriv R 0/R 0=actualPhaseTwo y a b 1/(6*actualPhaseOne y a b 1) := by
  intro P R
  letI : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  letI : IsFiniteMeasure P := by unfold P actualRigidRectangleGap; infer_instance
  letI : IsProbabilityMeasure parameterMeasure := parameter_probability
  obtain ⟨A,B⟩ := actual_rigid_rectangle_first_moments y a b ha hb
  have hR : R 0=a*b*actualPhaseOne y a b 1 := by
    have h : R 0=inverseGuideMoment P 1 0 := by
      simp [R,averagedResponse,inverseGuideMoment,integral_const]
    exact h.trans A
  have D := averaged_first P y hy (rigidGap_measure_floor y a b)
  change HasDerivAt R (-inverseGuideMoment P 2 0/6) 0 at D
  rw [B] at D
  refine ⟨hR,D,?_⟩
  rw [D.deriv,hR]
  by_cases H : actualPhaseOne y a b 1=0
  · simp [H]
  field_simp [H,ha.ne',hb.ne']

private theorem single_held_port_resolvent (S : SpectralPort (Fin 1)) (c lam : ℝ)
    (hc : 0≤c) (hlam : 0≤lam) :
    compressedPort S.dynamics c lam=(lam+S.mass 0^2+c)⁻¹ := by
  have hP : S.p 0=1 := by simpa using S.p_unit
  have h₀ : 0<lam+S.mass 0^2 := add_pos_of_nonneg_of_pos hlam (sq_pos_of_pos (S.positive 0))
  have h₁ : 0<lam+S.mass 0^2+c := add_pos_of_pos_of_nonneg h₀ hc
  have hT : S.T lam=(lam+S.mass 0^2)⁻¹ := by
    simp only [SpectralPort.T,SpectralPort.alpha,SpectralPort.beta,Fin.sum_univ_one,hP,one_mul]
    field_simp [h₀.ne']
    <;> ring
  rw [compressedPort,S.dynamics_T,hT]
  field_simp [h₀.ne',h₁.ne',show 1+c*(lam+S.mass 0^2)⁻¹≠0 by positivity]
  <;> ring

theorem original_single_level_pair_is_rigid_exposed (S : SpectralPort (Fin 1))
    (M x a b z : ℝ) (hx : 0≤x) (hz : 0≤z) :
    let y := S.mass 0^2+x
    pairKernelZ S.dynamics M x a b z =
      z*(M/(32*Real.pi^2))*averagedResponse (actualRigidRectangleGap y a b) z := by
  intro y
  let δ := S.mass 0^2
  have hd : 0<δ := sq_pos_of_pos (S.positive 0)
  have hg (i : Fin 1) : δ≤S.mass i^2 := by have : i=0 := Subsingleton.elim _ _; rw [this]
  have hy : 0<y := by unfold y; positivity
  let F := fun p : (ℝ×ℝ)×ℝ => (y+p.1.1+p.1.2+parameterFraction p.2*z)⁻¹
  letI : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  letI : IsProbabilityMeasure parameterMeasure := parameter_probability
  have IF : Integrable F ((exposureMeasure a b).prod parameterMeasure) := by
    apply (integrable_const y⁻¹).mono'
      (show Measurable F by unfold F parameterFraction; fun_prop).aestronglyMeasurable
    have hAE : ∀ᵐ p ∂((exposureMeasure a b).prod parameterMeasure),
        (p.1.1∈Ioc (0:ℝ) a ∧ p.1.2∈Ioc (0:ℝ) b) ∧ p.2∈Ioo (0:ℝ) 1 := by
      refine (Measure.ae_prod_iff_ae_ae
        ((measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)).inter
          (measurableSet_Ioc.preimage (measurable_snd.comp measurable_fst)) |>.inter
          (measurableSet_Ioo.preimage measurable_snd))).2 ?_
      filter_upwards [exposure_support_inner a b] with q hq
      exact parameter_ae.mono fun u hu => ⟨hq,hu⟩
    filter_upwards [hAE] with p hp
    have he : y≤y+p.1.1+p.1.2+parameterFraction p.2*z := by
      have H : 0≤parameterFraction p.2*z :=
        mul_nonneg (mul_nonneg hp.2.1.le (sub_nonneg.mpr hp.2.2.le)) hz
      linarith [hp.1.1.1,hp.1.2.1]
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hy.trans_le he).le)]
    exact inv_anti₀ hy he
  have hI := pair_integrable_all S.dynamics x a b (Real.sqrt z) δ hx hd (S.dynamics_gap δ hg)
  change Integrable (pairBody S.dynamics x (Real.sqrt z)) ((exposureMeasure a b).prod volume) at hI
  have hPair : pairIntegral S.dynamics x a b (Real.sqrt z) =
      Real.pi*(∫ p,F p ∂(exposureMeasure a b).prod parameterMeasure) := by
    unfold pairIntegral responseMeasure
    rw [integral_prod _ hI,integral_prod F IF,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [exposure_support_inner a b] with p hp
    let c := x+p.1+p.2
    let m := Real.sqrt (S.mass 0^2+c)
    have hc : 0≤c := by unfold c; linarith [hp.1.1,hp.2.1]
    have hm : 0<m := Real.sqrt_pos.2 (by positivity)
    have hms : m^2=S.mass 0^2+c := Real.sq_sqrt (by positivity)
    have E (k : ℝ×ℝ) : pairBody S.dynamics x (Real.sqrt z) (p,k)=barePair m m (Real.sqrt z) k := by
      unfold pairBody barePair
      change compressedPort S.dynamics c (magSq k)*compressedPort S.dynamics c (magSq (k.1+Real.sqrt z,k.2))=_
      rw [single_held_port_resolvent S c _ hc (by unfold magSq; positivity),
        single_held_port_resolvent S c _ hc (by unfold magSq; positivity),hms]
      congr 2 <;> ring
    simp_rw [E]
    rw [plane_pair_feynman m m (Real.sqrt z) hm hm,intervalIntegral.integral_of_le zero_le_one]
    congr 1
    apply integral_congr_ae (Filter.Eventually.of_forall _)
    intro u
    rw [Real.sq_sqrt hz]
    unfold F pairParameter mix
    rw [hms]
    congr 1
    unfold y c
    ring
  have hR : (∫ p,F p ∂(exposureMeasure a b).prod parameterMeasure) =
      averagedResponse (actualRigidRectangleGap y a b) z := by
    rw [integral_prod_symm F IF]
    unfold averagedResponse actualRigidRectangleGap
    apply integral_congr_ae (Filter.Eventually.of_forall _)
    intro u
    have hem : Measurable (fun q : ℝ×ℝ => y+q.1+q.2) := by fun_prop
    have heh : Measurable (fun m : ℝ => (m+parameterFraction u*z)⁻¹) := by fun_prop
    rw [integral_map hem.aemeasurable heh.aestronglyMeasurable]
  unfold pairKernelZ
  rw [hPair,hR]
  field_simp [Real.pi_ne_zero]

#print axioms original_single_level_pair_is_rigid_exposed
#print axioms actual_rectangular_pushforward
#print axioms literal_rectangular_scaling
#print axioms actual_rigid_rectangle_first_moments
#print axioms actual_rigid_phase_measured_moment_ratio
end SAQG.Full.Dynamics.PressureShare
