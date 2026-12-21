import Release.MeasuredAllTimelike
import Mathlib.Tactic

/-! Exact pointwise estimates for the very same source §30 pair absorption
and the diagonal branch sampled by the physical ν measure. No sign of
the integrated comparison is inferred without the actual tail moments. -/
namespace SAQG.Full.Dynamics.MovingShearUVScalar
open SAQG.Release.MeasuredAllTimelike
noncomputable section
open scoped ENNReal

def measuredNormalizedPair (m n s : ℝ) : ℝ :=
  if (m+n)^2<s then s/Real.sqrt (pairDiscriminant m n s) else 0

theorem same_normalized_pair_clamped_density (m n s : ℝ)
    (M : 0<m) (N : 0<n) (S : 0<s) :
    measuredNormalizedPair m n s=(s^2/2)*(physicalPairDensity s ((m^2,n^2),0)).toReal := by
  unfold measuredNormalizedPair physicalPairDensity
  dsimp only
  rw [Real.sqrt_sq M.le,Real.sqrt_sq N.le]
  by_cases K : (m+n)^2<s
  · rw [ite_eq_left K,ite_eq_left K]
    unfold oneBranchPairDensity
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (by positivity)]
    have H : 0 < pairDiscriminant m n s := by
      unfold pairDiscriminant
      apply mul_pos (sub_pos.mpr K)
      have B : (m-n)^2≤(m+n)^2 := by nlinarith [mul_pos M N]
      exact sub_pos.mpr (B.trans_lt K)
    field_simp [S.ne',(Real.sqrt_pos.2 H).ne']
  · simp [K]

/-- Literal lower quadratic bound for the compliance denominator, including
arbitrarily near each occupied threshold. -/
theorem inv_sqrt_one_sub_lower_quadratic (u : ℝ) (U : 0≤u) (T : u<1) :
    1+u/2+3*u^2/8≤(Real.sqrt (1-u))⁻¹ := by
  let p := 1+u/2+3*u^2/8
  let q := Real.sqrt (1-u)
  have Q : 0<q := Real.sqrt_pos.2 (sub_pos.mpr T)
  have P : 0≤p := by unfold p; positivity
  have E : q^2=1-u := Real.sq_sqrt (sub_nonneg.mpr T.le)
  have B : (p*q)^2≤1 := by
    rw [mul_pow,E]
    have L : 0≤u^3*(9*u^2+15*u+40)/64 := by positivity
    unfold p
    nlinarith
  have K : p*q≤1 := by
    by_contra! h
    have G := mul_pos (sub_pos.mpr h) (by linarith : 0<p*q+1)
    nlinarith
  simpa only [one_div] using (le_div_iff₀ Q).2 K

/-- Uniform quadratic upper bound on the common regular UV side of every
fixed branch, not a formal interchange of the unbounded ν tail. -/
theorem inv_sqrt_one_sub_upper_quadratic (u : ℝ) (U : 0≤u) (T : u≤1/2) :
    (Real.sqrt (1-u))⁻¹≤1+u/2+u^2 := by
  let p := 1+u/2+u^2
  let q := Real.sqrt (1-u)
  have Q : 0<q := Real.sqrt_pos.2 (by linarith)
  have P : 0≤p := by unfold p; positivity
  have E : q^2=1-u := Real.sq_sqrt (by linarith)
  have Y : u^3≤(1/2)^3 := pow_le_pow_left₀ U T 3
  have B : 1≤(p*q)^2 := by
    rw [mul_pow,E]
    have L : 0≤u^2*(5-4*u^3-5*u)/4 :=
      div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) (by norm_num)
    unfold p
    nlinarith
  have K : 1≤p*q := by
    by_contra! h
    have G := mul_pos (sub_pos.mpr h)
      (by have Z := mul_nonneg P Q.le; linarith : 0<1+p*q)
    nlinarith
  simpa only [one_div] using (div_le_iff₀ Q).2 K

/-- Above a uniform finite-body threshold, exact normalized actual pair
absorption has this explicit linear moment and bounded quadratic error. -/
theorem actual_pair_normalized_uv_upper (m n s : ℝ)
    (M : 0<m) (N : 0<n) (S : 4*(m^2+n^2)≤s) :
    measuredNormalizedPair m n s ≤ 1+(m^2+n^2)/s+4*(m^2+n^2)^2/s^2 := by
  let d := m^2+n^2
  let u := 2*d/s-(m^2-n^2)^2/s^2
  have D : 0<d := by unfold d; positivity
  have SP : 0<s := (show 0<4*d by positivity).trans_le S
  have K : (m+n)^2<s := by
    have L : (m+n)^2≤2*d := by unfold d; nlinarith [sq_nonneg (m-n)]
    exact L.trans_lt (by linarith)
  have U : u≤2*d/s := sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have U1 : u≤1/2 := U.trans ((div_le_iff₀ SP).2 (by linarith))
  have U0 : 0≤u := by
    have A : (m^2-n^2)^2≤d^2 := by unfold d; nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg n)]
    have B : d^2≤2*d*s := by nlinarith [mul_nonneg D.le (show 0≤2*s-d by linarith)]
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (sq_pos_of_pos SP)).2 (by
      have E : (2*d/s)*s^2=2*d*s := by field_simp
      rw [E]; exact A.trans B)
  have H : pairDiscriminant m n s=s^2*(1-u) := by
    unfold pairDiscriminant u d
    field_simp [SP.ne']
    ring
  unfold measuredNormalizedPair
  rw [ite_eq_left K,H,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq SP.le]
  have L : s/(s*Real.sqrt (1-u))=(Real.sqrt (1-u))⁻¹ := by
    have P : 0<Real.sqrt (1-u) := Real.sqrt_pos.2 (by linarith)
    field_simp [SP.ne',P.ne']
  rw [L]
  refine (inv_sqrt_one_sub_upper_quadratic u U0 U1).trans ?_
  have U2 := pow_le_pow_left₀ U0 U 2
  have E : (2*d/s)^2=4*d^2/s^2 := by rw [div_pow,mul_pow]; norm_num
  rw [E] at U2
  change 1+u/2+u^2≤1+d/s+4*d^2/s^2
  have KT : u/2≤d/s :=
    (div_le_div_of_nonneg_right U (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  linarith only [KT,U2]

/-- The ν experiment uses the exact same branch at equal gaps, not an
independently normalized high-side profile. -/
theorem actual_equal_gap_profile (y s : ℝ) (Y : 0<y) (S : 4*y<s) :
    measuredNormalizedPair (Real.sqrt y) (Real.sqrt y) s=(Real.sqrt (1-4*y/s))⁻¹ := by
  have Q := Real.sq_sqrt Y.le
  have SP : 0<s := (by positivity : 0<4*y).trans S
  have E : (Real.sqrt y+Real.sqrt y)^2=4*y := by nlinarith
  have U : 0<1-4*y/s := sub_pos.mpr ((div_lt_one SP).2 S)
  have H : pairDiscriminant (Real.sqrt y) (Real.sqrt y) s=s^2*(1-4*y/s) := by
    unfold pairDiscriminant
    rw [E,sub_self,zero_pow (by norm_num : 2≠0),sub_zero]
    field_simp [SP.ne']
  unfold measuredNormalizedPair
  rw [E,ite_eq_left S,H,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq SP.le]
  field_simp [SP.ne',(Real.sqrt_pos.2 U).ne']

theorem actual_compliance_pointwise_uv_lower (y s : ℝ) (Y : 0<y) (S : 4*y<s) :
    1+2*y/s+6*y^2/s^2 ≤ measuredNormalizedPair (Real.sqrt y) (Real.sqrt y) s := by
  have SP : 0<s := (by positivity : 0<4*y).trans S
  rw [actual_equal_gap_profile y s Y S]
  have H := inv_sqrt_one_sub_lower_quadratic (4*y/s) (by positivity) ((div_lt_one SP).2 S)
  convert H using 1
  field_simp [SP.ne']
  ring

#print axioms same_normalized_pair_clamped_density
#print axioms inv_sqrt_one_sub_lower_quadratic
#print axioms inv_sqrt_one_sub_upper_quadratic
#print axioms actual_pair_normalized_uv_upper
#print axioms actual_equal_gap_profile
#print axioms actual_compliance_pointwise_uv_lower
end end SAQG.Full.Dynamics.MovingShearUVScalar
