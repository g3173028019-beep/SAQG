import Release.CentreUnitaryCutoff

/-! Continuous bounded symbol for the fixed-momentum generator multiplied
by its physical mass resolvent, with a uniform cutoff removal estimate. -/
namespace SAQG.Release.CentreUnitaryCutoff
noncomputable section
set_option maxHeartbeats 850000

def boundedGenerator (p r : ℝ) : ℝ := Real.sqrt (p^2*r^2+r-r^2)

theorem boundedGenerator_continuous (p : ℝ) : Continuous (boundedGenerator p) := by
  unfold boundedGenerator
  fun_prop

theorem centreFrequency_times_spectrum (p δ r : ℝ) (hr : 0<r) (hr1 : r≤1) (hd : δ≤r) :
    r*centreFrequency p δ r=boundedGenerator p r := by
  unfold centreFrequency boundedGenerator
  rw [max_eq_left hd]
  conv_lhs =>
    arg 1
    rw [←Real.sqrt_sq hr.le]
  rw [←Real.sqrt_mul (sq_nonneg r)]
  congr 1
  field_simp [hr.ne']

theorem weighted_centreGenerator_cutoff (p δ r : ℝ) (hd : 0<δ) (hd1 : δ≤1)
    (hr : 0≤r) (hr1 : r≤1) :
    |r*centreFrequency p δ r-boundedGenerator p r| ≤
      2*Real.sqrt ((p^2+1)*δ) := by
  by_cases h : δ≤r
  · rw [centreFrequency_times_spectrum p δ r (hd.trans_le h) hr1 h,sub_self,abs_zero]
    positivity
  have hrδ : r≤δ := (lt_of_not_ge h).le
  have hr2 : r^2≤δ := (pow_le_pow_left₀ hr hrδ 2).trans (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)])
  have hb : boundedGenerator p r≤Real.sqrt ((p^2+1)*δ) := by
    unfold boundedGenerator
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg p)]
  have hc : r*centreFrequency p δ r≤Real.sqrt ((p^2+1)*δ) := by
    unfold centreFrequency
    rw [max_eq_right hrδ]
    conv_lhs =>
      arg 1
      rw [←Real.sqrt_sq hr]
    rw [←Real.sqrt_mul (sq_nonneg r)]
    apply Real.sqrt_le_sqrt
    have hrd : r^2 ≤ δ^2 := pow_le_pow_left₀ hr hrδ 2
    have hinv : 0 ≤ δ⁻¹ := inv_nonneg.mpr hd.le
    have hk := mul_le_mul_of_nonneg_right hrd hinv
    have he : δ^2*δ⁻¹=δ := by field_simp [hd.ne']
    rw [he] at hk
    nlinarith [mul_le_mul_of_nonneg_right hr2 (sq_nonneg p),sq_nonneg r]
  have hx : 0≤r*centreFrequency p δ r := mul_nonneg hr (Real.sqrt_nonneg _)
  have hy : 0≤boundedGenerator p r := Real.sqrt_nonneg _
  calc
    |r*centreFrequency p δ r-boundedGenerator p r| ≤
        r*centreFrequency p δ r+boundedGenerator p r := by
      rw [abs_le]
      constructor <;> linarith
    _ ≤ _ := by linarith

#print axioms centreFrequency_times_spectrum
#print axioms weighted_centreGenerator_cutoff
end
end SAQG.Release.CentreUnitaryCutoff
