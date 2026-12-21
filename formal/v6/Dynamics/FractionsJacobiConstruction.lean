import Dynamics.FractionsOrthonormalPolynomial

/-! Construct the real three-term Jacobi law from the actual
orthonormal polynomials of an atomless measured residual. The
subdiagonal is the ratio of two positive monic norms. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory Polynomial
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1850000

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
variable (hSupport : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1)

def measuredJacobiUpper (μ : Measure ℝ) (i : ℕ) : ℝ :=
  measuredMonicNorm μ (i+1)/measuredMonicNorm μ i

def measuredJacobiDiagonal (μ : Measure ℝ) (i : ℕ) : ℝ :=
  measuredPolyPair μ (Polynomial.X*measuredOrthoPoly μ i) (measuredOrthoPoly μ i)

include hSupport in
theorem measuredJacobiUpper_pos (i : ℕ) :
    0<measuredJacobiUpper μ i :=
  div_pos (measuredMonicNorm_pos μ hSupport (i+1)) (measuredMonicNorm_pos μ hSupport i)

include hSupport in
omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
theorem measuredJacobiDiagonal_nonneg (i : ℕ) : 0≤measuredJacobiDiagonal μ i := by
  unfold measuredJacobiDiagonal measuredPolyPair
  apply integral_nonneg_of_ae
  filter_upwards [hSupport] with t ht
  rw [Polynomial.eval_mul,Polynomial.eval_X,mul_assoc]
  exact mul_nonneg ht.1 (mul_self_nonneg ((measuredOrthoPoly μ i).eval t))

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
private theorem measuredPolyPair_X_swap (p q : ℝ[X]) :
    measuredPolyPair μ (Polynomial.X*p) q=measuredPolyPair μ p (Polynomial.X*q) := by
  unfold measuredPolyPair
  apply integral_congr_ae
  filter_upwards with t
  simp only [Polynomial.eval_mul,Polynomial.eval_X]
  ring

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
private theorem shiftedMeasured_coeff_above (n k : ℕ) (hk : n+1<k) :
    (Polynomial.X*measuredOrthoPoly μ n).coeff k=0 := by
  obtain ⟨l,rfl⟩ : ∃ l,k=l+1 := ⟨k-1,by omega⟩
  rw [Polynomial.coeff_X_mul]
  exact measuredOrthoPoly_coeff_above μ n l (by omega)

private def stripTop (μ : Measure ℝ) (i : ℕ) : ℝ[X] :=
  Polynomial.X*measuredOrthoPoly μ i-Polynomial.C (measuredJacobiUpper μ i)*measuredOrthoPoly μ (i+1)

include hSupport in
private theorem stripTop_coeff_zero (i k : ℕ) (h : i+1≤k) :
    (stripTop μ i).coeff k=0 := by
  unfold stripTop
  rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul]
  rcases eq_or_lt_of_le h with e|e
  · subst k
    rw [Polynomial.coeff_X_mul,measuredOrthoPoly_coeff_top,measuredOrthoPoly_coeff_top,measuredJacobiUpper]
    have hN := (measuredMonicNorm_pos μ hSupport i).ne'
    have hS := (measuredMonicNorm_pos μ hSupport (i+1)).ne'
    field_simp [hN,hS]
    ring
  · rw [shiftedMeasured_coeff_above μ i k e,measuredOrthoPoly_coeff_above μ (i+1) k e,mul_zero,sub_zero]

include hSupport in
theorem measuredJacobi_adjacent_pair (i : ℕ) :
    measuredPolyPair μ (Polynomial.X*measuredOrthoPoly μ i) (measuredOrthoPoly μ (i+1))=
      measuredJacobiUpper μ i := by
  have hd := measuredOrthoPoly_kills_all_lower μ hSupport (i+1) (stripTop μ i)
    (fun k hk => stripTop_coeff_zero μ hSupport i k hk)
  rw [measuredPolyPair_comm,stripTop,measuredPolyPair_sub μ hSupport,measuredPolyPair_C_mul,
    measuredOrthoPoly_unit μ hSupport,mul_one,sub_eq_zero] at hd
  exact hd

private def stripLower (μ : Measure ℝ) (i : ℕ) : ℝ[X] :=
  if i=0 then 0 else Polynomial.C (measuredJacobiUpper μ (i-1))*measuredOrthoPoly μ (i-1)

private def recurrenceResidual (μ : Measure ℝ) (i : ℕ) : ℝ[X] :=
  stripTop μ i-Polynomial.C (measuredJacobiDiagonal μ i)*measuredOrthoPoly μ i-stripLower μ i

include hSupport in
private theorem recurrenceResidual_coeff_zero (i k : ℕ) (h : i+1≤k) :
    (recurrenceResidual μ i).coeff k=0 := by
  unfold recurrenceResidual
  rw [Polynomial.coeff_sub,Polynomial.coeff_sub,stripTop_coeff_zero μ hSupport i k h,
    Polynomial.coeff_C_mul,measuredOrthoPoly_coeff_above μ i k (by omega),mul_zero,sub_zero]
  unfold stripLower
  by_cases hi : i=0
  · simp [hi]
  · rw [ite_eq_right hi,Polynomial.coeff_C_mul,measuredOrthoPoly_coeff_above μ (i-1) k (by omega),mul_zero,sub_zero]

include hSupport in
private theorem recurrenceResidual_pair_zero (i j : ℕ) (hj : j ≤ i) :
    measuredPolyPair μ (recurrenceResidual μ i) (measuredOrthoPoly μ j)=0 := by
  let P := measuredOrthoPoly μ
  have hTop : measuredPolyPair μ (P (i+1)) (P j)=0 := by
    rw [measuredOrthoPoly_orthonormal μ hSupport,ite_eq_right (show i+1≠j by omega)]
  have hEq (n : ℕ) : measuredPolyPair μ (P n) (P j)=if n=j then 1 else 0 :=
    measuredOrthoPoly_orthonormal μ hSupport n j
  have hLow :
      measuredPolyPair μ (stripLower μ i) (P j)=
        if i=0 then 0 else measuredJacobiUpper μ (i-1)*(if i-1=j then 1 else 0) := by
    unfold stripLower
    by_cases hi : i=0
    · simp [hi,measuredPolyPair]
    · rw [ite_eq_right hi,ite_eq_right hi,measuredPolyPair_C_mul,hEq (i-1)]
  unfold recurrenceResidual stripTop
  rw [measuredPolyPair_sub μ hSupport,measuredPolyPair_sub μ hSupport,measuredPolyPair_sub μ hSupport,
    measuredPolyPair_C_mul,measuredPolyPair_C_mul,hTop,mul_zero,sub_zero,hEq i,hLow]
  by_cases hij : i=j
  · subst j
    have he : measuredPolyPair μ (Polynomial.X*P i) (P i)=measuredJacobiDiagonal μ i := rfl
    rw [he,ite_eq_left rfl,mul_one,sub_self]
    by_cases hi : i=0
    · simp [hi]
    · rw [ite_eq_right hi,ite_eq_right (show i-1≠i by omega),mul_zero,sub_zero]
  · rw [ite_eq_right hij,mul_zero,sub_zero]
    by_cases hAdj : i-1=j
    · have hi : i≠0 := by omega
      have he : j+1=i := by omega
      have hA : measuredPolyPair μ (Polynomial.X*P i) (P j)=measuredJacobiUpper μ j := by
        rw [measuredPolyPair_X_swap,measuredPolyPair_comm,←he]
        exact measuredJacobi_adjacent_pair μ hSupport j
      rw [hA,ite_eq_right hi,ite_eq_left hAdj,hAdj,mul_one,sub_self]
    · have hi : i≠0 := by omega
      have hJ : j+1 < i := by omega
      have hA : measuredPolyPair μ (Polynomial.X*P i) (P j)=0 := by
        rw [measuredPolyPair_X_swap]
        exact measuredOrthoPoly_kills_all_lower μ hSupport i (Polynomial.X*P j)
          (fun k hk => shiftedMeasured_coeff_above μ j k (hJ.trans_le hk))
      rw [hA,ite_eq_right hi,ite_eq_right hAdj,mul_zero,sub_zero]

include hSupport in
theorem measuredJacobi_recurrence_polynomial (i : ℕ) : recurrenceResidual μ i=0 := by
  let Q := recurrenceResidual μ i
  by_contra hQ
  have hne : Q≠0 := hQ
  let n := Q.natDegree
  let c := Q.leadingCoeff*measuredMonicNorm μ n
  have hc : c≠0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hne) (measuredMonicNorm_pos μ hSupport n).ne'
  have hn : n ≤ i := by
    by_contra h
    have hC := recurrenceResidual_coeff_zero μ hSupport i n (by omega)
    change Q.coeff n=0 at hC
    rw [Polynomial.coeff_natDegree] at hC
    exact (Polynomial.leadingCoeff_ne_zero.mpr hne) hC
  let B := Q-Polynomial.C c*measuredOrthoPoly μ n
  have hB (k : ℕ) (hk : n≤k) : B.coeff k=0 := by
    unfold B
    rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le hk with e|e
    · subst k
      rw [Polynomial.coeff_natDegree,measuredOrthoPoly_coeff_top]
      unfold c
      rw [mul_assoc,mul_inv_cancel₀ (measuredMonicNorm_pos μ hSupport n).ne',mul_one,sub_self]
    · have hq : Q.coeff k=0 := Polynomial.coeff_eq_zero_of_natDegree_lt e
      rw [hq,measuredOrthoPoly_coeff_above μ n k e,mul_zero,sub_zero]
  have hT := measuredOrthoPoly_kills_all_lower μ hSupport n B hB
  rw [measuredPolyPair_comm,show B=Q-Polynomial.C c*measuredOrthoPoly μ n from rfl,
    measuredPolyPair_sub μ hSupport,measuredPolyPair_C_mul,measuredOrthoPoly_unit μ hSupport,mul_one] at hT
  rw [show measuredPolyPair μ Q (measuredOrthoPoly μ n)=0 from recurrenceResidual_pair_zero μ hSupport i n hn,
    zero_sub,neg_eq_zero] at hT
  exact hc hT

include hSupport in
theorem measuredJacobi_curve_recurrence (i : ℕ) (t : ℝ) :
    t*(measuredOrthoPoly μ i).eval t=
      measuredJacobiDiagonal μ i*(measuredOrthoPoly μ i).eval t+
      measuredJacobiUpper μ i*(measuredOrthoPoly μ (i+1)).eval t+
      (if i=0 then 0 else measuredJacobiUpper μ (i-1)*(measuredOrthoPoly μ (i-1)).eval t) := by
  have he := congrArg (fun p : ℝ[X] => p.eval t) (measuredJacobi_recurrence_polynomial μ hSupport i)
  unfold recurrenceResidual stripTop stripLower at he
  by_cases hi : i=0
  · simp only [ite_eq_left hi,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_C,Polynomial.eval_zero] at he ⊢
    linarith only [he]
  · simp only [ite_eq_right hi,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_C,Polynomial.eval_zero] at he ⊢
    linarith only [he]

omit [NullSingletonClass μ] in
theorem measuredOrthoPoly_zero : measuredOrthoPoly μ 0=1 := by
  have hM : measuredMonicOrthogonal μ 0=1 := by
    unfold measuredMonicOrthogonal coordinatePolynomial
    simp
  have hN : measuredMonicNorm μ 0=1 := by
    rw [measuredMonicNorm,hM]
    simp [measuredPolyPair]
  rw [measuredOrthoPoly,hM,hN,inv_one,Polynomial.C_1,mul_one]

def actualMeasuredJacobi : MeasuredJacobi μ where
  J :=
    { diagonal := measuredJacobiDiagonal μ
      upper := measuredJacobiUpper μ
      diagonal_nonneg := measuredJacobiDiagonal_nonneg μ hSupport
      upper_nonneg := fun i => (measuredJacobiUpper_pos μ hSupport i).le }
  p := fun i t => (measuredOrthoPoly μ i).eval t
  active := fun _ => true
  p_zero := by
    funext t
    change (measuredOrthoPoly μ 0).eval t=1
    rw [measuredOrthoPoly_zero μ,Polynomial.eval_one]
  zero_active := rfl
  orthonormal := by
    intro i j
    simpa [measuredPolyPair] using measuredOrthoPoly_orthonormal μ hSupport i j
  moment_integrable := fun n i => by
    simpa only [Polynomial.eval_pow,Polynomial.eval_X] using
      measuredPolyPair_integrable μ hSupport (Polynomial.X^n) (measuredOrthoPoly μ i)
  pair_integrable := fun i j =>
    measuredPolyPair_integrable μ hSupport (measuredOrthoPoly μ i) (measuredOrthoPoly μ j)
  recurrence := fun i => Filter.Eventually.of_forall (measuredJacobi_curve_recurrence μ hSupport i)

#print axioms measuredJacobi_adjacent_pair
#print axioms measuredJacobi_recurrence_polynomial
#print axioms actualMeasuredJacobi
#print axioms measuredJacobiUpper_pos
#print axioms measuredJacobiDiagonal_nonneg
#print axioms measuredJacobi_curve_recurrence
#print axioms measuredOrthoPoly_zero
end
end SAQG.Full.Dynamics.Fractions
