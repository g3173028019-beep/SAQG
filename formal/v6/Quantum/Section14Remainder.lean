import Quantum.Triplet
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Explicit fourth-order error in the actual normalized hyperbolic
and compact multipliers, including the zero eigenvalue gap.
The exact ratio lemma is also used under the positive physical
spectral integral in the next module. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Filter Asymptotics
open scoped Topology
namespace SAQG.Quantum

noncomputable def section14Sinhc (x : ℝ) : ℝ := if x=0 then 1 else Real.sinh x/x

theorem section14Sin_fifthBound (x : ℝ) :
    |Real.sin x-(x-x^3/6)| ≤ |x|^5/120 := by
  have hp (y : ℝ) (h : 0 ≤ y) :
      |Real.sin y-(y-y^3/6)| ≤ |y|^5/120 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sin_ge_sub_cube h)),abs_of_nonneg h]
    linarith only [Real.sin_le_sub_cube_add_pow_five h]
  by_cases hx : 0 ≤ x
  · exact hp x hx
  · have h := hp (-x) (by linarith)
    rw [Real.sin_neg,abs_neg] at h
    rw [show -Real.sin x-(-x-(-x)^3/6) = -(Real.sin x-(x-x^3/6)) by ring,abs_neg] at h
    exact h

theorem section14Sinh_fifthBound (x : ℝ) (hx : |x| ≤ 1) :
    |Real.sinh x-(x+x^3/6)| ≤ |x|^5/100 := by
  let P (y : ℝ) := 1+y+y^2/2+y^3/6+y^4/24
  have hP (y : ℝ) : (∑ i ∈ Finset.range 5, y^i/(i.factorial:ℝ)) = P y := by
    norm_num [P,Finset.sum_range_succ,Nat.factorial] <;> ring
  have hBound (y : ℝ) (hy : |y| ≤ 1) : |Real.exp y-P y| ≤ |y|^5/100 := by
    have h := Real.exp_bound hy (n := 5) (by decide)
    rw [hP] at h
    norm_num at h
    linarith only [h]
  have hE : Real.sinh x-(x+x^3/6) = ((Real.exp x-P x)-(Real.exp (-x)-P (-x)))/2 := by
    rw [Real.sinh_eq]
    unfold P
    ring
  have hm := hBound (-x) (by simpa only [abs_neg] using hx)
  rw [abs_neg] at hm
  have hA : |(Real.exp x-P x)-(Real.exp (-x)-P (-x))| ≤
      |Real.exp x-P x| + |Real.exp (-x)-P (-x)| := abs_sub _ _
  rw [hE,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hA,hBound x hx,hm]

theorem section14Sinc_fourthBound (x : ℝ) :
    |Real.sinc x-(1-x^2/6)| ≤ |x|^4/120 := by
  by_cases hx : x=0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx,show Real.sin x/x-(1-x^2/6) =
      (Real.sin x-(x-x^3/6))/x by field_simp [hx] <;> ring,abs_div]
    apply (div_le_iff₀ (abs_pos.mpr hx)).2
    convert section14Sin_fifthBound x using 1
    ring

theorem section14Sinhc_fourthBound (x : ℝ) (hx : |x| ≤ 1) :
    |section14Sinhc x-(1+x^2/6)| ≤ |x|^4/100 := by
  by_cases h : x=0
  · simp [h,section14Sinhc]
  · unfold section14Sinhc
    rw [if_neg h,show Real.sinh x/x-(1+x^2/6) =
      (Real.sinh x-(x+x^3/6))/x by field_simp [h] <;> ring,abs_div]
    apply (div_le_iff₀ (abs_pos.mpr h)).2
    convert section14Sinh_fifthBound x hx using 1
    ring

theorem section14Sinhc_sq_ge_one (x : ℝ) : 1 ≤ (section14Sinhc x)^2 := by
  by_cases h : x=0
  · simp [h,section14Sinhc]
  · rw [← one_pow (2:ℕ)]
    apply sq_le_sq.mpr
    rw [abs_one,section14Sinhc,if_neg h,abs_div,Real.abs_sinh,le_div_iff₀ (abs_pos.mpr h),one_mul]
    exact (Real.self_le_sinh_iff).2 (abs_nonneg _)

private theorem section14Square_remainder (f c x : ℝ) (hx : |x| ≤ 1) (hc : |c| ≤ 1/6)
    (hf : |f-(1+c*x^2)| ≤ |x|^4/100) :
    |f^2-(1+2*c*x^2)| ≤ |x|^4 := by
  let p := 1+c*x^2
  let r := |x|^4
  have hx' : |x| ≤ |(1:ℝ)| := by simpa only [abs_one] using hx
  have hxx : x^2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq.mpr hx')
  have hr : r ≤ 1 := by
    unfold r
    exact pow_le_one₀ (abs_nonneg _) hx
  have hp : |p| ≤ 2 := by
    calc
      _ ≤ |(1:ℝ)|+|c*x^2| := abs_add_le _ _
      _ ≤ 2 := by
        rw [abs_one,abs_mul,abs_of_nonneg (sq_nonneg x)]
        have h := mul_le_mul hc hxx (sq_nonneg _) (by norm_num : (0:ℝ)≤1/6)
        linarith only [h]
  have hfp : |f+p| ≤ 5 := by
    have hh := abs_add_le (f-p) (2*p)
    rw [show f-p+2*p=f+p by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    change |f-p| ≤ r/100 at hf
    linarith only [hh,hf,hp,hr]
  have hc2 : c^2 ≤ (1/6:ℝ)^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg (by norm_num : (0:ℝ)≤1/6)] using hc)
  have hR : |(f-p)*(f+p)| ≤ r/20 := by
    rw [abs_mul]
    change |f-p| ≤ r/100 at hf
    have hh := mul_le_mul hf hfp (abs_nonneg _) (by positivity : 0≤r/100)
    linarith only [hh]
  have hC : |c^2*x^4| ≤ r/36 := by
    have he : x^4 = r := by
      unfold r
      rw [← abs_pow,abs_of_nonneg (by positivity : 0≤x^4)]
    rw [abs_of_nonneg (by positivity : 0≤c^2*x^4),he]
    have hh := mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤r)
    linarith only [hh]
  have hEq : f^2-(1+2*c*x^2) = (f-p)*(f+p)+c^2*x^4 := by unfold p; ring
  rw [hEq]
  have h := abs_add_le ((f-p)*(f+p)) (c^2*x^4)
  linarith only [h,hR,hC,show 0≤r by positivity]

theorem section14Sinc_sq_fourthBound (x : ℝ) (hx : |x| ≤ 1) :
    |(Real.sinc x)^2-(1-x^2/3)| ≤ |x|^4 := by
  have h := section14Sinc_fourthBound x
  have hC : |(-1/6:ℝ)| ≤ 1/6 := by norm_num
  have hh : |Real.sinc x-(1+(-1/6:ℝ)*x^2)| ≤ |x|^4/100 := by
    rw [show (1+(-1/6:ℝ)*x^2) = 1-x^2/6 by ring]
    have hp : 0 ≤ |x|^4 := by positivity
    linarith only [h,hp]
  have hh' := section14Square_remainder (Real.sinc x) (-1/6) x hx hC hh
  rw [show (1+2*(-1/6:ℝ)*x^2) = 1-x^2/3 by ring] at hh'
  exact hh'

theorem section14Sinhc_sq_fourthBound (x : ℝ) (hx : |x| ≤ 1) :
    |(section14Sinhc x)^2-(1+x^2/3)| ≤ |x|^4 := by
  have hC : |(1/6:ℝ)| ≤ 1/6 := by norm_num
  have h := section14Sinhc_fourthBound x hx
  have hh' := section14Square_remainder (section14Sinhc x) (1/6) x hx hC
    (by rwa [show (1+(1/6:ℝ)*x^2) = 1+x^2/6 by ring])
  rw [show (1+2*(1/6:ℝ)*x^2) = 1+x^2/3 by ring] at hh'
  exact hh'

theorem section14_ratio_fourthBound_from_average
    (Δ B f C : ℝ) (hΔ : |Δ| ≤ 1) (hf : 0 ≤ f) (hC : 0 ≤ C)
    (hB : |B-(1-f*Δ^2)| ≤ C*|Δ|^4) :
    |B/(section14Sinhc Δ)^2 - (1-(1/3+f)*Δ^2)| ≤
      (C+(1+(1/3+f))+(1/3)*(1/3+f))*|Δ|^4 := by
  let A := (section14Sinhc Δ)^2
  let Q := 1-(1/3+f)*Δ^2
  let R := |Δ|^4
  have hA : 1 ≤ A := section14Sinhc_sq_ge_one Δ
  have hAp : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hAerr : |A-(1+Δ^2/3)| ≤ R := section14Sinhc_sq_fourthBound Δ hΔ
  have hR : Δ^4=R := by
    unfold R
    rw [← abs_pow,abs_of_nonneg (by positivity : 0≤Δ^4)]
  have hΔ' : |Δ| ≤ |(1:ℝ)| := by simpa only [abs_one] using hΔ
  have hΔ2 : Δ^2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq.mpr hΔ')
  have hQ : |Q| ≤ 1+(1/3+f) := by
    unfold Q
    have h := abs_sub (1:ℝ) ((1/3+f)*Δ^2)
    rw [abs_one,abs_of_nonneg (by positivity : 0≤(1/3+f)*Δ^2)] at h
    have hh := mul_le_mul_of_nonneg_left hΔ2 (by positivity : 0≤1/3+f)
    linarith only [h,hh]
  have hEq : B/A-Q = (B-(1-f*Δ^2)-Q*(A-(1+Δ^2/3))+(1/3)*(1/3+f)*Δ^4)/A := by
    unfold Q
    field_simp [hAp.ne'] <;> ring
  rw [hEq,abs_div,abs_of_pos hAp]
  apply (div_le_iff₀ hAp).2
  rw [hR]
  have hProd : |Q*(A-(1+Δ^2/3))| ≤ (1+(1/3+f))*R := by
    rw [abs_mul]
    exact mul_le_mul hQ hAerr (abs_nonneg _) (by positivity)
  have hSum := abs_add_le (B-(1-f*Δ^2)-Q*(A-(1+Δ^2/3))) ((1/3)*(1/3+f)*R)
  rw [abs_of_nonneg (by positivity : 0≤(1/3)*(1/3+f)*R)] at hSum
  have hSub := abs_sub (B-(1-f*Δ^2)) (Q*(A-(1+Δ^2/3)))
  have hFin : |B-(1-f*Δ^2)-Q*(A-(1+Δ^2/3))+(1/3)*(1/3+f)*R| ≤
      (C+(1+(1/3+f))+(1/3)*(1/3+f))*R := by
    change |B-(1-f*Δ^2)| ≤ C*R at hB
    linarith only [hSum,hSub,hB,hProd]
  exact hFin.trans (le_mul_of_one_le_right (by positivity) hA)

#print axioms section14Sinc_sq_fourthBound
#print axioms section14Sinhc_sq_fourthBound
#print axioms section14_ratio_fourthBound_from_average
end SAQG.Quantum
