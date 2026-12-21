import Dynamics.OrderPoisson
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The exact law of a nonnegative exponential jump mixture and of
its Poisson compound with unit proper-time drift. Rates can vanish
for projectors that are invisible to the original support column. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal
namespace SAQG.Full.Dynamics

theorem expMeasure_strict_positive_support (r : ℝ) :
    ∀ᵐ x ∂expMeasure r, 0 < x := by
  rw [ae_iff]
  change expMeasure r (Ioi (0:ℝ))ᶜ = 0
  rw [compl_Ioi]
  unfold expMeasure gammaMeasure
  rw [withDensity_apply _ measurableSet_Iic,← restrict_Iio_eq_restrict_Iic]
  exact lintegral_exponentialPDF_of_nonpos (r:=r) (le_rfl : (0:ℝ) ≤ 0)

theorem exponentialJump_laplace (r lam : ℝ) (hr : 0 < r) (hlam : 0 ≤ lam) :
    (∫⁻ x, laplaceFactor lam x ∂expMeasure r) = ENNReal.ofReal (r/(r+lam)) := by
  have hF (x : ℝ) : exponentialPDF r x*laplaceFactor lam x =
      (Ici (0:ℝ)).indicator (fun y => ENNReal.ofReal (r*Real.exp (-(r+lam)*y))) x := by
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx,Set.indicator_of_mem (show x ∈ Ici (0:ℝ) from hx)]
      unfold laplaceFactor
      rw [← ENNReal.ofReal_mul (by positivity),mul_assoc,← Real.exp_add]
      rw [show -(r*x)+(-lam*x)=-(r+lam)*x by ring]
    · rw [exponentialPDF_of_neg (lt_of_not_ge hx),zero_mul,Set.indicator_of_notMem hx]
  change (∫⁻ x, laplaceFactor lam x ∂volume.withDensity (exponentialPDF r)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (exponentialPDF r) from
      ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r))
    (by unfold laplaceFactor; fun_prop : Measurable (laplaceFactor lam))]
  change (∫⁻ x, exponentialPDF r x * laplaceFactor lam x) = _
  simp_rw [hF]
  rw [lintegral_indicator measurableSet_Ici,← restrict_Ioi_eq_restrict_Ici]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_const_mul,integral_exp_mul_Ioi (a:= -(r+lam)) (by linarith) 0]
    simp only [mul_zero,Real.exp_zero,div_eq_mul_inv]
    rw [inv_neg]
    congr 1
    ring
  · exact (integrableOn_exp_mul_Ioi (a:= -(r+lam)) (by linarith) 0).const_mul r
  · exact Eventually.of_forall (fun _ => by positivity)

structure PositiveJumpRates (ι : Type*) [Fintype ι] where
  scale : ι → ℝ
  rate : ι → ℝ
  scale_pos : ∀ i, 0 < scale i
  rate_nonneg : ∀ i, 0 ≤ rate i
  total_pos : 0 < ∑ i, rate i

variable {ι : Type*} [Fintype ι]

def PositiveJumpRates.total (Q : PositiveJumpRates ι) : ℝ := ∑ i, Q.rate i

def PositiveJumpRates.jumpMix (Q : PositiveJumpRates ι) : Measure ℝ :=
  Measure.sum (fun i => ENNReal.ofReal (Q.rate i/Q.total) • expMeasure (Q.scale i))

instance (Q : PositiveJumpRates ι) : IsProbabilityMeasure Q.jumpMix := by
  constructor
  unfold PositiveJumpRates.jumpMix
  rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  have hi (i : ι) : expMeasure (Q.scale i) univ=1 := by
    letI := isProbabilityMeasure_expMeasure (Q.scale_pos i)
    exact measure_univ
  simp only [Measure.smul_apply,smul_eq_mul,hi,mul_one]
  have hT : 0 < Q.total := Q.total_pos
  calc
    _ = ENNReal.ofReal (∑ i, Q.rate i / Q.total) :=
      (ENNReal.ofReal_sum_of_nonneg (s:=Finset.univ) (f:=fun i => Q.rate i / Q.total)
        (fun i _ => div_nonneg (Q.rate_nonneg i) hT.le)).symm
    _ = _ := by
      rw [← Finset.sum_div]
      change ENNReal.ofReal (Q.total/Q.total)=1
      rw [div_self hT.ne',ENNReal.ofReal_one]

theorem PositiveJumpRates.jumpMix_ae_pos (Q : PositiveJumpRates ι) : ∀ᵐ x ∂Q.jumpMix, 0 < x := by
  rw [ae_iff]
  unfold PositiveJumpRates.jumpMix
  change (Measure.sum (fun i => ENNReal.ofReal (Q.rate i/Q.total) • expMeasure (Q.scale i)))
    (Ioi (0:ℝ))ᶜ=0
  rw [Measure.sum_apply _ measurableSet_Ioi.compl]
  refine tsum_eq_zero_iff.2 ?_
  intro i
  have h := expMeasure_strict_positive_support (Q.scale i)
  rw [ae_iff] at h
  change expMeasure (Q.scale i) (Ioi (0:ℝ))ᶜ = 0 at h
  rw [Measure.smul_apply,h,smul_zero]

theorem PositiveJumpRates.jumpMix_pos (Q : PositiveJumpRates ι) : 0 < Q.jumpMix (Ioi 0) := by
  have h : (Ioi (0:ℝ)) =ᵐ[Q.jumpMix] univ := by
    filter_upwards [Q.jumpMix_ae_pos] with x hx
    simp [hx]
  rw [measure_congr h,measure_univ]
  norm_num

def PositiveJumpRates.bJump (Q : PositiveJumpRates ι) (lam : ℝ) : ℝ :=
  ∑ i, (Q.rate i/Q.total)*(Q.scale i/(Q.scale i+lam))

theorem PositiveJumpRates.bJump_nonneg (Q : PositiveJumpRates ι) (lam : ℝ) (hlam : 0 ≤ lam) :
    0 ≤ Q.bJump lam := by
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (div_nonneg (Q.rate_nonneg i) Q.total_pos.le)
    (div_nonneg (Q.scale_pos i).le (add_nonneg (Q.scale_pos i).le hlam)))

theorem PositiveJumpRates.jumpMix_laplace (Q : PositiveJumpRates ι) (lam : ℝ) (hlam : 0 ≤ lam) :
    (∫⁻ x, laplaceFactor lam x ∂Q.jumpMix) = ENNReal.ofReal (Q.bJump lam) := by
  unfold PositiveJumpRates.jumpMix PositiveJumpRates.bJump
  rw [lintegral_sum_measure,tsum_fintype]
  simp_rw [lintegral_smul_measure,smul_eq_mul,fun i =>
    exponentialJump_laplace (Q.scale i) lam (Q.scale_pos i) hlam]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl (fun i _ => (ENNReal.ofReal_mul
      (div_nonneg (Q.rate_nonneg i) Q.total_pos.le)).symm)
  · exact fun i _ => mul_nonneg (div_nonneg (Q.rate_nonneg i) Q.total_pos.le)
      (div_nonneg (Q.scale_pos i).le (add_nonneg (Q.scale_pos i).le hlam))

theorem PositiveJumpRates.bJump_exponent (Q : PositiveJumpRates ι) (lam : ℝ) (hlam : 0 ≤ lam) :
    Q.total*(1-Q.bJump lam) = ∑ i, Q.rate i*(lam/(lam+Q.scale i)) := by
  unfold PositiveJumpRates.bJump
  rw [mul_sub,mul_one,Finset.mul_sum]
  have H (i : ι) : Q.total*(Q.rate i/Q.total*(Q.scale i/(Q.scale i+lam))) =
      Q.rate i*(Q.scale i/(Q.scale i+lam)) := by
    have hT : Q.total ≠ 0 := Q.total_pos.ne'
    rw [← mul_assoc, mul_comm Q.total, div_mul_cancel₀ _ hT]
  simp_rw [H]
  rw [show Q.total=(∑ i, Q.rate i) from rfl,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_comm lam]
  have h := add_pos_of_pos_of_nonneg (Q.scale_pos i) hlam
  field_simp [h.ne']
  ring

def PositiveJumpRates.timeLaw (Q : PositiveJumpRates ι) (t : ℝ) : Measure ℝ :=
  driftCompoundTimeLaw Q.jumpMix (Real.toNNReal (t*Q.total)) t

instance (Q : PositiveJumpRates ι) (t : ℝ) : IsProbabilityMeasure (Q.timeLaw t) :=
  driftCompoundTimeLaw_probability Q.jumpMix _ _

theorem PositiveJumpRates.timeLaw_lower (Q : PositiveJumpRates ι) (t : ℝ) :
    ∀ᵐ x ∂Q.timeLaw t, t ≤ x :=
  driftCompoundTimeLaw_bound Q.jumpMix _ t (Q.jumpMix_ae_pos.mono (fun _ h => h.le))

theorem PositiveJumpRates.timeLaw_positive_jump (Q : PositiveJumpRates ι) (t : ℝ) (ht : 0 < t) :
    0 < Q.timeLaw t (Ioi t) :=
  driftCompoundTimeLaw_positive_jump Q.jumpMix _ t (Real.toNNReal_pos.2 (mul_pos ht Q.total_pos)) Q.jumpMix_pos

theorem PositiveJumpRates.timeLaw_laplace (Q : PositiveJumpRates ι) (t lam : ℝ)
    (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    (∫⁻ x, laplaceFactor lam x ∂Q.timeLaw t) =
      ENNReal.ofReal (Real.exp (-t*(lam+(∑ i, Q.rate i*(lam/(lam+Q.scale i)))))) := by
  unfold PositiveJumpRates.timeLaw
  rw [driftCompoundTimeLaw_laplace _ _ _ _ _ (Q.bJump_nonneg lam hlam) (Q.jumpMix_laplace lam hlam),
    Real.coe_toNNReal (t*Q.total) (mul_nonneg ht (show 0 ≤ Q.total from Q.total_pos.le))]
  congr 2
  rw [mul_assoc,Q.bJump_exponent lam hlam]
  ring

#print axioms exponentialJump_laplace
#print axioms PositiveJumpRates.timeLaw_positive_jump
#print axioms PositiveJumpRates.timeLaw_laplace
end SAQG.Full.Dynamics
