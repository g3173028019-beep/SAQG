import Dynamics.FractionsOrthogonalPolynomials

/-! True normalization of the measured monic solutions. Their
orthogonality is to every lower-degree polynomial, not only to a
chosen external orthonormal family. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory Polynomial
open scoped Polynomial BigOperators
noncomputable section
set_option maxHeartbeats 1300000

def measuredPolyPair (μ : Measure ℝ) (p q : ℝ[X]) : ℝ :=
  ∫ t,p.eval t*q.eval t ∂μ

theorem measuredPolyPair_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (support : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1) (p q : ℝ[X]) :
    Integrable (fun t => p.eval t*q.eval t) μ := by
  have h := (p.continuous.mul q.continuous).continuousOn.integrableOn_compact
    (μ:=μ) (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  unfold IntegrableOn at h
  rwa [Measure.restrict_eq_self_of_ae_mem support] at h

theorem measuredPolyPair_comm (μ : Measure ℝ) (p q : ℝ[X]) :
    measuredPolyPair μ p q=measuredPolyPair μ q p := by
  unfold measuredPolyPair
  simp only [mul_comm]

theorem measuredPolyPair_C_mul (μ : Measure ℝ) (p q : ℝ[X]) (a : ℝ) :
    measuredPolyPair μ (Polynomial.C a*p) q=a*measuredPolyPair μ p q := by
  unfold measuredPolyPair
  simp only [Polynomial.eval_mul,Polynomial.eval_C,mul_assoc,integral_const_mul]

theorem measuredPolyPair_sub (μ : Measure ℝ) [IsFiniteMeasure μ]
    (support : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1) (p q r : ℝ[X]) :
    measuredPolyPair μ (p-q) r=measuredPolyPair μ p r-measuredPolyPair μ q r := by
  unfold measuredPolyPair
  simp only [Polynomial.eval_sub,sub_mul]
  exact integral_sub (measuredPolyPair_integrable μ support p r) (measuredPolyPair_integrable μ support q r)

theorem measuredPolyPair_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (support : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1) (p : ℝ[X]) (h : p≠0) :
    0<measuredPolyPair μ p p := by
  simpa only [measuredPolyPair,pow_two] using atomless_polynomial_square_pos μ support p h

def measuredMonicNorm (μ : Measure ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (measuredPolyPair μ (measuredMonicOrthogonal μ n) (measuredMonicOrthogonal μ n))

def measuredOrthoPoly (μ : Measure ℝ) (n : ℕ) : ℝ[X] :=
  Polynomial.C ((measuredMonicNorm μ n)⁻¹)*measuredMonicOrthogonal μ n

theorem measuredMonicNorm_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (support : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1) (n : ℕ) :
    0<measuredMonicNorm μ n := by
  apply Real.sqrt_pos.mpr
  apply measuredPolyPair_pos μ support
  intro he
  have hc := (measuredMonicOrthogonal_determined_degree μ n).1
  rw [he,Polynomial.coeff_zero] at hc
  norm_num at hc

theorem measuredOrthoPoly_coeff_top (μ : Measure ℝ) (n : ℕ) :
    (measuredOrthoPoly μ n).coeff n=(measuredMonicNorm μ n)⁻¹ := by
  unfold measuredOrthoPoly
  rw [Polynomial.coeff_C_mul,(measuredMonicOrthogonal_determined_degree μ n).1,mul_one]

theorem measuredOrthoPoly_coeff_above (μ : Measure ℝ) (n k : ℕ) (h : n<k) :
    (measuredOrthoPoly μ n).coeff k=0 := by
  unfold measuredOrthoPoly
  rw [Polynomial.coeff_C_mul,(measuredMonicOrthogonal_determined_degree μ n).2 k h,mul_zero]

theorem measuredMonicOrthogonal_kills_all_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (support : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1)
    (n : ℕ) (p : ℝ[X]) (low : ∀ k≥n,p.coeff k=0) :
    measuredPolyPair μ (measuredMonicOrthogonal μ n) p=0 := by
  classical
  let q := measuredMonicOrthogonal μ n
  have hP (t : ℝ) : q.eval t*p.eval t=
      ∑ i∈p.support,p.coeff i*(q.eval t*t^i) := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_X,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hh (j : ℕ) : Integrable (fun t : ℝ => q.eval t*t^j) μ := by
    have H := measuredPolyPair_integrable μ support q (Polynomial.X^j)
    simpa only [Polynomial.eval_pow,Polynomial.eval_X] using H
  unfold measuredPolyPair
  change (∫ t,q.eval t*p.eval t ∂μ)=0
  simp_rw [hP]
  rw [integral_finsetSum _ (fun i _ => (hh i).const_mul _)]
  apply Finset.sum_eq_zero
  intro i hi
  have hil : i<n := by
    by_contra hn
    exact (Polynomial.mem_support_iff.mp hi) (low i (le_of_not_gt hn))
  have hI := measuredMonicOrthogonal_kills_lower_monomials μ support n ⟨i,hil⟩
  rw [integral_const_mul,hI,mul_zero]

theorem measuredOrthoPoly_kills_all_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (support : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1)
    (n : ℕ) (p : ℝ[X]) (low : ∀ k≥n,p.coeff k=0) :
    measuredPolyPair μ (measuredOrthoPoly μ n) p=0 := by
  rw [measuredOrthoPoly,measuredPolyPair_C_mul,
    measuredMonicOrthogonal_kills_all_lower μ support n p low,mul_zero]

theorem measuredOrthoPoly_unit (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (support : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1) (n : ℕ) :
    measuredPolyPair μ (measuredOrthoPoly μ n) (measuredOrthoPoly μ n)=1 := by
  let q := measuredMonicOrthogonal μ n
  let s := measuredMonicNorm μ n
  have hp : 0<s := measuredMonicNorm_pos μ support n
  have hQ : 0≤measuredPolyPair μ q q :=
    integral_nonneg (fun t=>mul_self_nonneg (q.eval t))
  have hs : s^2=measuredPolyPair μ q q := Real.sq_sqrt hQ
  have h : measuredOrthoPoly μ n=Polynomial.C (s⁻¹)*q := rfl
  rw [h,measuredPolyPair_C_mul,measuredPolyPair_comm μ q,
    measuredPolyPair_C_mul,←hs]
  field_simp [hp.ne']

theorem measuredOrthoPoly_orthonormal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (support : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1) (i j : ℕ) :
    measuredPolyPair μ (measuredOrthoPoly μ i) (measuredOrthoPoly μ j)=if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    simp only [ite_true,measuredOrthoPoly_unit μ support]
  · rw [ite_eq_right h]
    rcases lt_or_gt_of_ne h with H|H
    · rw [measuredPolyPair_comm]
      exact measuredOrthoPoly_kills_all_lower μ support j _ (fun k hk =>
        measuredOrthoPoly_coeff_above μ i k (H.trans_le hk))
    · exact measuredOrthoPoly_kills_all_lower μ support i _ (fun k hk =>
        measuredOrthoPoly_coeff_above μ j k (H.trans_le hk))

#print axioms measuredMonicNorm_pos
#print axioms measuredOrthoPoly_coeff_top
#print axioms measuredMonicOrthogonal_kills_all_lower
#print axioms measuredOrthoPoly_orthonormal
#print axioms measuredPolyPair_integrable
#print axioms measuredPolyPair_comm
#print axioms measuredPolyPair_C_mul
#print axioms measuredPolyPair_sub
#print axioms measuredPolyPair_pos
#print axioms measuredOrthoPoly_coeff_above
#print axioms measuredOrthoPoly_kills_all_lower
#print axioms measuredOrthoPoly_unit
end
end SAQG.Full.Dynamics.Fractions
