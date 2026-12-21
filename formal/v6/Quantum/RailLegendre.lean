import Quantum.SharedCharge
import Mathlib.Tactic.LinearCombination

/-! Exact noncompact accelerated clock Legendre transform at fixed
registered orientation; no approximation in rate or recoil. -/

namespace SAQG.Quantum

noncomputable def railLagr (I nu v : ℝ) : ℝ :=
  I*nu^2*(1-Real.sqrt (1-(v/nu)^2))

private theorem dial_cauchy (d t : ℝ) (ht : t^2 ≤ 1) :
    d*t+Real.sqrt (1-t^2) ≤ Real.sqrt (1+d^2) := by
  have hsq := Real.sq_sqrt (sub_nonneg.mpr ht)
  apply Real.le_sqrt_of_sq_le
  nlinarith only [hsq, sq_nonneg (t-d*Real.sqrt (1-t^2)),
    congrArg (fun y => (d^2)*y) hsq]

theorem rail_legendre_upper (I nu D v : ℝ) (hi : 0 < I) (hn : 0 < nu)
    (hv : |v| ≤ nu) :
    D*v-railLagr I nu v ≤ railCost I nu D := by
  have h : (v/nu)^2 ≤ 1 := by
    have h1 : |v/nu| ≤ 1 := by rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, one_mul]; exact hv
    simpa using (sq_le_sq.mpr (by simpa using h1 : |v/nu| ≤ |(1:ℝ)|))
  have hk := mul_le_mul_of_nonneg_left (dial_cauchy (D/(I*nu)) (v/nu) h)
    (show 0 ≤ I*nu^2 by positivity)
  rw [railLagr,railCost,← mul_pow,← div_pow]
  have he : I*nu^2*(D/(I*nu)*(v/nu)+Real.sqrt (1-(v/nu)^2)) =
      D*v+I*nu^2*Real.sqrt (1-(v/nu)^2) := by
    field_simp [hi.ne',hn.ne']
  rw [he] at hk
  nlinarith only [hk]

theorem rail_rate_subluminal (I nu D : ℝ) (hi : 0 < I) (hn : 0 < nu) :
    |railRate I nu D| < nu := by
  let q := Real.sqrt (1+(D/(I*nu))^2)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hqs : q^2 = 1+(D/(I*nu))^2 := Real.sq_sqrt (by positivity)
  have hf : railRate I nu D = nu*((D/(I*nu))/q) := by
    unfold railRate
    rw [← mul_pow,← div_pow]
    change D/(I*q) = _
    field_simp [hi.ne',hn.ne',hq.ne']
  rw [hf,abs_mul,abs_of_pos hn, mul_lt_iff_lt_one_right hn,abs_div,abs_of_pos hq,
    div_lt_iff₀ hq,one_mul]
  simpa only [abs_abs, abs_of_pos hq] using
    (sq_lt_sq.mp (show |D/(I*nu)|^2 < q^2 by rw [sq_abs, hqs]; linarith))

theorem rail_legendre_attains (I nu D : ℝ) (hi : 0 < I) (hn : 0 < nu) :
    D*railRate I nu D-railLagr I nu (railRate I nu D) = railCost I nu D := by
  let d := D/(I*nu)
  let q := Real.sqrt (1+d^2)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hs : q^2 = 1+d^2 := Real.sq_sqrt (by positivity)
  have hD : D = I*nu*d := by dsimp [d]; field_simp
  have hv : railRate I nu D = nu*(d/q) := by
    unfold railRate
    rw [← mul_pow,← div_pow]
    change D/(I*q) = _
    dsimp [d]; field_simp [hi.ne',hn.ne',hq.ne']
  have hsqrt : Real.sqrt (1-(d/q)^2) = q⁻¹ := by
    have h : 1-(d/q)^2 = (q⁻¹)^2 := by
      field_simp [hq.ne']
      linarith only [hs]
    rw [h,Real.sqrt_sq (inv_nonneg.mpr hq.le)]
  rw [railLagr,railCost,hv, ← mul_pow, ← div_pow, hD]
  have hv' : nu*(d/q)/nu = d/q := by field_simp
  have hd' : I*nu*d/(I*nu) = d := by field_simp
  rw [hv',hsqrt,hd']
  change I*nu*d*(nu*(d/q))-I*nu^2*(1-q⁻¹) = I*nu^2*(q-1)
  calc
    _ = I*nu^2*((1+d^2)/q-1) := by
      rw [add_div]
      simp [div_eq_mul_inv] <;> ring
    _ = _ := by
      have hq' : q^2/q = q := by rw [pow_two, mul_div_cancel_right₀ _ hq.ne']
      rw [← hs,hq']

end SAQG.Quantum
