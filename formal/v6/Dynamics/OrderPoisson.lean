import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.Distributions.Exponential

/-! An explicit compound Poisson integration law, avoiding a postulated
joint process or a choice of random samples. The series is a sum of positive
measures whose coefficients are the actual Poisson probabilities. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Nat
namespace SAQG.Full.Dynamics

abbrev laplaceFactor (lam x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-lam*x))

theorem laplaceFactor_add (lam x y : ℝ) :
    laplaceFactor lam (x+y)=laplaceFactor lam x*laplaceFactor lam y := by
  simp only [laplaceFactor,show -lam*(x+y)=(-lam*x)+(-lam*y) by ring,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]

def oneTimeJumpSum (J : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => (oneTimeJumpSum J n).conv J

instance oneTimeJumpSum_probability (J : Measure ℝ) [IsProbabilityMeasure J] (n : ℕ) :
    IsProbabilityMeasure (oneTimeJumpSum J n) := by
  induction n with
  | zero => change IsProbabilityMeasure (Measure.dirac (0:ℝ)); infer_instance
  | succ n hn =>
    letI := hn
    change IsProbabilityMeasure ((oneTimeJumpSum J n).conv J)
    infer_instance

theorem oneTimeJumpSum_laplace (J : Measure ℝ) [IsProbabilityMeasure J] (lam : ℝ) (n : ℕ) :
    (∫⁻ x, laplaceFactor lam x ∂oneTimeJumpSum J n) = (∫⁻ x,laplaceFactor lam x ∂J)^n := by
  induction n with
  | zero => simp [oneTimeJumpSum,laplaceFactor,lintegral_dirac']
  | succ n hn =>
    have hL : Measurable (laplaceFactor lam) := by unfold laplaceFactor; fun_prop
    rw [oneTimeJumpSum,Measure.lintegral_conv hL]
    simp_rw [laplaceFactor_add,lintegral_const_mul _ hL]
    rw [lintegral_mul_const _ hL,hn,pow_succ]

theorem oneTimeJumpSum_nonnegative (J : Measure ℝ) [IsProbabilityMeasure J]
    (hJ : ∀ᵐ x ∂J, 0 ≤ x) (n : ℕ) : ∀ᵐ x ∂oneTimeJumpSum J n, 0 ≤ x := by
  induction n with
  | zero => simpa [oneTimeJumpSum,ae_dirac_eq]
  | succ n hn =>
    change ∀ᵐ x ∂(oneTimeJumpSum J n).conv J, 0 ≤ x
    unfold Measure.conv
    have hm : Measurable (fun x : ℝ × ℝ => x.1+x.2) := measurable_fst.add measurable_snd
    rw [ae_map_iff (p := fun x : ℝ => 0 ≤ x) hm.aemeasurable measurableSet_Ici]
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_le measurable_const (measurable_fst.add measurable_snd))).2 ?_
    exact hn.mono (fun x hx => hJ.mono (fun y hy => add_nonneg hx hy))

def compoundTimeLaw (J : Measure ℝ) (ρ : ℝ≥0) : Measure ℝ :=
  Measure.sum (fun n => poissonMeasure ρ {n} • oneTimeJumpSum J n)

instance compoundTimeLaw_probability (J : Measure ℝ) [IsProbabilityMeasure J] (ρ : ℝ≥0) :
    IsProbabilityMeasure (compoundTimeLaw J ρ) := by
  constructor
  unfold compoundTimeLaw
  simp only [Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply, measure_univ,smul_eq_mul,mul_one,
    poissonMeasure_singleton]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (hasSum_one_poissonMeasure ρ).summable,(hasSum_one_poissonMeasure ρ).tsum_eq]
  norm_num

theorem compoundTimeLaw_nonnegative (J : Measure ℝ) [IsProbabilityMeasure J] (ρ : ℝ≥0)
    (hJ : ∀ᵐ x ∂J, 0 ≤ x) : ∀ᵐ x ∂compoundTimeLaw J ρ, 0 ≤ x := by
  rw [ae_iff]
  unfold compoundTimeLaw
  change (Measure.sum (fun n => poissonMeasure ρ {n} • oneTimeJumpSum J n)) (Ici (0:ℝ))ᶜ=0
  rw [Measure.sum_apply _ measurableSet_Ici.compl]
  simp only [Measure.smul_apply,smul_eq_mul]
  refine tsum_eq_zero_iff.2 ?_
  intro n
  have h := oneTimeJumpSum_nonnegative J hJ n
  rw [ae_iff] at h
  change (oneTimeJumpSum J n) (Ici (0:ℝ))ᶜ=0 at h
  rw [h,mul_zero]

theorem compoundTimeLaw_positive_jump (J : Measure ℝ) [IsProbabilityMeasure J] (ρ : ℝ≥0)
    (hρ : 0 < ρ) (hJ : 0 < J (Ioi 0)) : 0 < compoundTimeLaw J ρ (Ioi 0) := by
  have hOne : oneTimeJumpSum J 1 = J := by
    change (Measure.dirac (0:ℝ)).conv J=J
    exact Measure.dirac_zero_conv J
  unfold compoundTimeLaw
  rw [Measure.sum_apply _ measurableSet_Ioi]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum 1)
  rw [Measure.smul_apply,smul_eq_mul,hOne,poissonMeasure_singleton]
  exact ENNReal.mul_pos_iff.2 ⟨ENNReal.ofReal_pos.2 (by positivity),hJ⟩

/-- Exact exponential generating sum of repeated Laplace factors. -/
theorem compoundTimeLaw_laplace (J : Measure ℝ) [IsProbabilityMeasure J]
    (ρ : ℝ≥0) (lam L : ℝ) (hL : 0 ≤ L)
    (hJ : (∫⁻ x, laplaceFactor lam x ∂J)=ENNReal.ofReal L) :
    (∫⁻ x, laplaceFactor lam x ∂compoundTimeLaw J ρ) =
      ENNReal.ofReal (Real.exp (-(ρ:ℝ)*(1-L))) := by
  unfold compoundTimeLaw
  simp only [lintegral_sum_measure,lintegral_smul_measure,smul_eq_mul,oneTimeJumpSum_laplace,hJ,
    poissonMeasure_singleton]
  have hE := (NormedSpace.expSeries_div_hasSum_exp ((ρ:ℝ)*L)).mul_left (Real.exp (-(ρ:ℝ)))
  have hH : HasSum (fun n : ℕ => Real.exp (-(ρ:ℝ))*((ρ:ℝ)*L)^n/(n)!) (Real.exp (-(ρ:ℝ)*(1-L))) := by
    convert hE using 1
    · funext n; ring
    · rw [← Real.exp_eq_exp_ℝ,← Real.exp_add]
      congr 1
      ring
  have hEq (n : ℕ) :
      ENNReal.ofReal (Real.exp (-(ρ:ℝ))*(ρ:ℝ)^n/(n)!) * (ENNReal.ofReal L)^n =
        ENNReal.ofReal (Real.exp (-(ρ:ℝ))*((ρ:ℝ)*L)^n/(n)!) := by
    rw [← ENNReal.ofReal_pow hL,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow]
    ring
  simp_rw [hEq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hH.summable,hH.tsum_eq]

def driftCompoundTimeLaw (J : Measure ℝ) (ρ : ℝ≥0) (t : ℝ) : Measure ℝ :=
  (compoundTimeLaw J ρ).map (fun x => t+x)

instance driftCompoundTimeLaw_probability (J : Measure ℝ) [IsProbabilityMeasure J]
    (ρ : ℝ≥0) (t : ℝ) : IsProbabilityMeasure (driftCompoundTimeLaw J ρ t) := by
  unfold driftCompoundTimeLaw
  infer_instance

theorem driftCompoundTimeLaw_bound (J : Measure ℝ) [IsProbabilityMeasure J] (ρ : ℝ≥0)
    (t : ℝ) (hJ : ∀ᵐ x ∂J, 0 ≤ x) : ∀ᵐ x ∂driftCompoundTimeLaw J ρ t, t ≤ x := by
  unfold driftCompoundTimeLaw
  have hm : Measurable (fun x : ℝ => t+x) := measurable_const.add measurable_id
  rw [ae_map_iff (p := fun x : ℝ => t ≤ x) hm.aemeasurable measurableSet_Ici]
  exact (compoundTimeLaw_nonnegative J ρ hJ).mono (fun x hx => by linarith)

theorem driftCompoundTimeLaw_positive_jump (J : Measure ℝ) [IsProbabilityMeasure J] (ρ : ℝ≥0)
    (t : ℝ) (hρ : 0 < ρ) (hJ : 0 < J (Ioi 0)) : 0 < driftCompoundTimeLaw J ρ t (Ioi t) := by
  unfold driftCompoundTimeLaw
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have hPre : (fun x : ℝ => t+x) ⁻¹' Ioi t = Ioi 0 := by
    ext x
    change t<t+x ↔ 0<x
    constructor <;> intro h <;> linarith
  rw [hPre]
  exact compoundTimeLaw_positive_jump J ρ hρ hJ

theorem driftCompoundTimeLaw_laplace (J : Measure ℝ) [IsProbabilityMeasure J]
    (ρ : ℝ≥0) (t lam L : ℝ) (hL : 0 ≤ L)
    (hJ : (∫⁻ x, laplaceFactor lam x ∂J)=ENNReal.ofReal L) :
    (∫⁻ x, laplaceFactor lam x ∂driftCompoundTimeLaw J ρ t) =
      ENNReal.ofReal (Real.exp (-lam*t-(ρ:ℝ)*(1-L))) := by
  unfold driftCompoundTimeLaw
  rw [lintegral_map (by unfold laplaceFactor; fun_prop) (by fun_prop)]
  simp_rw [laplaceFactor_add]
  rw [lintegral_const_mul _ (by unfold laplaceFactor; fun_prop),compoundTimeLaw_laplace J ρ lam L hL hJ]
  unfold laplaceFactor
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,sub_eq_add_neg]
  congr 2
  ring

/-- Coherent measurability in the incoming proper time and any
other probe parameters. It follows by the explicit Poisson sum over
fixed convolution laws; no measurable eigenbasis is used. -/
theorem driftCompoundTimeLaw_lintegral_measurable {E : Type*} [MeasurableSpace E]
    (J : Measure ℝ) [IsProbabilityMeasure J]
    (ρ : E → ℝ≥0) (t : E → ℝ) (f : E × ℝ → ℝ≥0∞)
    (hr : Measurable ρ) (ht : Measurable t) (hf : Measurable f) :
    Measurable (fun y => ∫⁻ x, f (y,x) ∂driftCompoundTimeLaw J (ρ y) (t y)) := by
  have hForm (y : E) : (∫⁻ x, f (y,x) ∂driftCompoundTimeLaw J (ρ y) (t y)) =
      ∑' n, ENNReal.ofReal (Real.exp (-(ρ y:ℝ)) * (ρ y:ℝ)^n/(n)!)
        * ∫⁻ x, f (y,t y+x) ∂oneTimeJumpSum J n := by
    unfold driftCompoundTimeLaw
    have hfy : Measurable (fun x => f (y,x)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_map hfy (by fun_prop)]
    unfold compoundTimeLaw
    simp only [lintegral_sum_measure,lintegral_smul_measure,smul_eq_mul,poissonMeasure_singleton]
  simp_rw [hForm]
  apply Measurable.tsum
  intro n
  have hR : Measurable (fun y : E => (ρ y : ℝ)) := measurable_coe_nnreal_real.comp hr
  have hC : Measurable (fun y => ENNReal.ofReal (Real.exp (-(ρ y:ℝ)) * (ρ y:ℝ)^n/(n)!)) := by
    fun_prop
  have hP : Measurable (fun y : E × ℝ => f (y.1,t y.1+y.2)) :=
    hf.comp (measurable_fst.prodMk ((ht.comp measurable_fst).add measurable_snd))
  exact hC.mul hP.lintegral_prod_right'

#print axioms driftCompoundTimeLaw_lintegral_measurable
#print axioms compoundTimeLaw_laplace
#print axioms driftCompoundTimeLaw_positive_jump
#print axioms driftCompoundTimeLaw_laplace
end SAQG.Full.Dynamics
