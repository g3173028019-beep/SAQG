import Dynamics.OrderActualJump
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A measured small exponential moment of the actual compound law.
This supplies a uniform envelope for higher effective-time moments
of the physical two-leg chart. It is not an analytic continuation of
an unknown physical port: the bound follows from the literal positive
exponential jump densities. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum
open scoped ENNReal NNReal
namespace SAQG.Full.Dynamics

private theorem exponentialJump_laplace_extended (r l : ℝ) (hr : 0 < r) (hrl : 0 < r+l) :
    (∫⁻ x, laplaceFactor l x ∂expMeasure r) = ENNReal.ofReal (r/(r+l)) := by
  have hF (x : ℝ) : exponentialPDF r x*laplaceFactor l x =
      (Ici (0:ℝ)).indicator (fun y => ENNReal.ofReal (r*Real.exp (-(r+l)*y))) x := by
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx,Set.indicator_of_mem (show x ∈ Ici (0:ℝ) from hx)]
      unfold laplaceFactor
      rw [← ENNReal.ofReal_mul (by positivity),mul_assoc,← Real.exp_add,
        show -(r*x)+(-l*x)=-(r+l)*x by ring]
    · rw [exponentialPDF_of_neg (lt_of_not_ge hx),zero_mul,Set.indicator_of_notMem hx]
  change (∫⁻ x, laplaceFactor l x ∂volume.withDensity (exponentialPDF r)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (exponentialPDF r) from
      ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r))
    (by unfold laplaceFactor; fun_prop : Measurable (laplaceFactor l))]
  change (∫⁻ x, exponentialPDF r x * laplaceFactor l x) = _
  simp_rw [hF]
  rw [lintegral_indicator measurableSet_Ici,← restrict_Ioi_eq_restrict_Ici,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_const_mul,integral_exp_mul_Ioi (a:= -(r+l)) (by linarith) 0]
    simp only [mul_zero,Real.exp_zero,div_eq_mul_inv]
    rw [inv_neg]
    congr 1
    ring
  · exact (integrableOn_exp_mul_Ioi (a:= -(r+l)) (by linarith) 0).const_mul r
  · exact Eventually.of_forall (fun _ => by positivity)

variable {ι : Type*} [Fintype ι]

private theorem jumpMix_laplace_extended (Q : PositiveJumpRates ι) (l : ℝ)
    (hl : ∀ i, 0 < Q.scale i+l) :
    (∫⁻ x, laplaceFactor l x ∂Q.jumpMix) = ENNReal.ofReal (Q.bJump l) := by
  unfold PositiveJumpRates.jumpMix PositiveJumpRates.bJump
  rw [lintegral_sum_measure,tsum_fintype]
  simp_rw [lintegral_smul_measure,smul_eq_mul,fun i =>
    exponentialJump_laplace_extended (Q.scale i) l (Q.scale_pos i) (hl i)]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl (fun i _ => (ENNReal.ofReal_mul
      (div_nonneg (Q.rate_nonneg i) Q.total_pos.le)).symm)
  · exact fun i _ => mul_nonneg (div_nonneg (Q.rate_nonneg i) Q.total_pos.le)
      (div_nonneg (Q.scale_pos i).le (hl i).le)

private theorem bJump_exponent_extended (Q : PositiveJumpRates ι) (l : ℝ)
    (hl : ∀ i, 0 < Q.scale i+l) :
    Q.total*(1-Q.bJump l) = ∑ i, Q.rate i*(l/(l+Q.scale i)) := by
  unfold PositiveJumpRates.bJump
  rw [mul_sub,mul_one,Finset.mul_sum]
  have H (i : ι) : Q.total*(Q.rate i/Q.total*(Q.scale i/(Q.scale i+l))) =
      Q.rate i*(Q.scale i/(Q.scale i+l)) := by
    have hT : Q.total ≠ 0 := Q.total_pos.ne'
    rw [← mul_assoc, mul_comm Q.total, div_mul_cancel₀ _ hT]
  simp_rw [H]
  rw [show Q.total=(∑ i, Q.rate i) from rfl,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_comm l]
  field_simp [(hl i).ne']
  ring

def PositiveJumpRates.positiveExponent (Q : PositiveJumpRates ι) (ε : ℝ) : ℝ :=
  ε+∑ i, Q.rate i*(ε/(Q.scale i-ε))

theorem PositiveJumpRates.timeLaw_exponentialMoment (Q : PositiveJumpRates ι) (t ε : ℝ)
    (ht : 0 ≤ t) (hε : ∀ i, 0 < Q.scale i-ε) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (ε*x)) ∂Q.timeLaw t) =
      ENNReal.ofReal (Real.exp (t*Q.positiveExponent ε)) := by
  have hL (i : ι) : 0 < Q.scale i+(-ε) := by simpa only [sub_eq_add_neg] using hε i
  have hB : 0 ≤ Q.bJump (-ε) := by
    unfold PositiveJumpRates.bJump
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (div_nonneg (Q.rate_nonneg i) Q.total_pos.le)
      (div_nonneg (Q.scale_pos i).le (hL i).le))
  have h := driftCompoundTimeLaw_laplace Q.jumpMix (Real.toNNReal (t*Q.total)) t (-ε)
    (Q.bJump (-ε)) hB (jumpMix_laplace_extended Q (-ε) hL)
  rw [Real.coe_toNNReal (t*Q.total) (mul_nonneg ht (show 0 ≤ Q.total from Q.total_pos.le))] at h
  simp only [laplaceFactor,neg_neg] at h
  unfold PositiveJumpRates.timeLaw
  rw [h]
  congr 2
  rw [mul_assoc,bJump_exponent_extended Q (-ε) hL]
  unfold PositiveJumpRates.positiveExponent
  simp only [show ∀ x : ℝ, -ε+x=x-ε from fun x => by ring,neg_div,mul_neg,Finset.sum_neg_distrib]
  ring

/-- One positive tilt works for every proper time. The upper bound
can be made smaller than any specified positive bare gap. -/
theorem PositiveJumpRates.small_exponentialMoment (Q : PositiveJumpRates ι) (A : ℝ) (hA : 0 < A) :
    ∃ ε > 0, (∀ i, 0 < Q.scale i-ε) ∧ Q.positiveExponent ε ≤ A/2 := by
  let R := ∑ i, (Q.scale i)⁻¹
  let C := 1+2*∑ i, Q.rate i/(Q.scale i)
  have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => inv_nonneg.2 (Q.scale_pos i).le)
  have hC : 0 < C := by
    have hN : 0 ≤ ∑ i, Q.rate i/(Q.scale i) :=
      Finset.sum_nonneg (fun i _ => div_nonneg (Q.rate_nonneg i) (Q.scale_pos i).le)
    unfold C
    linarith
  let ε := min (1/(2*(R+1))) (A/(2*C))
  have hε : 0 < ε := lt_min (div_pos one_pos (by linarith)) (div_pos hA (by positivity))
  have h₁ : ε ≤ 1/(2*(R+1)) := min_le_left _ _
  have h₂ : ε ≤ A/(2*C) := min_le_right _ _
  have hS (i : ι) : 2*ε ≤ Q.scale i := by
    have hri : (Q.scale i)⁻¹ ≤ R :=
      Finset.single_le_sum (f:=fun j => (Q.scale j)⁻¹)
        (fun j _ => inv_nonneg.2 (Q.scale_pos j).le) (Finset.mem_univ i)
    have hI := inv_anti₀ (inv_pos.2 (Q.scale_pos i)) (hri.trans (le_add_of_nonneg_right zero_le_one))
    rw [inv_inv] at hI
    calc
      _ ≤ 2*(1/(2*(R+1))) := mul_le_mul_of_nonneg_left h₁ (by norm_num)
      _ = (R+1)⁻¹ := by
        have hn : R+1 ≠ 0 := by linarith
        field_simp [hn]
      _ ≤ _ := hI
  have hεr (i : ι) : 0 < Q.scale i-ε := by linarith [hS i]
  refine ⟨ε,hε,hεr,?_⟩
  have hBound (i : ι) :
      Q.rate i*(ε/(Q.scale i-ε)) ≤ (2*ε)*(Q.rate i/(Q.scale i)) := by
    have hr := Q.scale_pos i
    have H := inv_anti₀ (show 0 < Q.scale i/2 by positivity)
      (show Q.scale i/2 ≤ Q.scale i-ε by linarith [hS i])
    have HM := mul_le_mul_of_nonneg_left H (mul_nonneg (Q.rate_nonneg i) hε.le)
    simp [div_eq_mul_inv,mul_inv_rev] at HM ⊢
    linarith only [HM,show Q.rate i*ε*((Q.scale i)⁻¹*2) =
      2*ε*(Q.rate i*(Q.scale i)⁻¹) by ring]
  have hMid : Q.positiveExponent ε ≤ ε*C := by
    unfold PositiveJumpRates.positiveExponent C
    have H := Finset.sum_le_sum (s:=Finset.univ) (fun (i : ι) _ => hBound i)
    rw [← Finset.mul_sum] at H
    linarith only [H,show ε+2*ε*∑ i, Q.rate i/Q.scale i =
      ε*(1+2*∑ i, Q.rate i/Q.scale i) by ring]
  have hA' := (le_div_iff₀ (show 0 < 2*C by positivity)).1 h₂
  exact hMid.trans (by linarith)

#print axioms PositiveJumpRates.timeLaw_exponentialMoment
#print axioms PositiveJumpRates.small_exponentialMoment
end SAQG.Full.Dynamics
