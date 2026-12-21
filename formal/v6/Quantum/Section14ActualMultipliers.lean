import Quantum.Section14ExpDifferential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Main.tex 4224–4249, the exact two actual homogeneous readings.
The real derivative sandwiches the true derivative of exp(2B)
between exp(-B) matrices. The compact derivative is the genuine
derivative at exp(i c B); c=0 is treated by the continuous calibrated
coefficient, not an undefined division by zero. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix NormedSpace
namespace SAQG.Quantum

noncomputable def section14MetricHalfRate (b : Triplet → ℝ) (H : Section14Mat ℝ) :
    Section14Mat ℝ :=
  let E := exp (diagonal (fun i => -b i))
  let D := diagonal (fun i => 2*b i)
  (1/2:ℝ) • (E * section14ExpFD D ((2:ℝ) • H) * E)

private theorem section14RealTelescope (a b : ℝ) :
    Real.exp (-a)*(Real.exp (2*a)-Real.exp (2*b))*Real.exp (-b) =
      2*Real.sinh (a-b) := by
  rw [Real.sinh_eq]
  have hL : Real.exp (-a)*Real.exp (2*a)*Real.exp (-b) = Real.exp (a-b) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hR : Real.exp (-a)*Real.exp (2*b)*Real.exp (-b) = Real.exp (-(a-b)) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [mul_sub,sub_mul,hL,hR]
  ring

theorem section14MetricHalfRate_exact (b : Triplet → ℝ) (H : Section14Mat ℝ) (i j : Triplet) :
    section14MetricHalfRate b H i j =
      (if b i=b j then 1 else Real.sinh (b i-b j)/(b i-b j))*H i j := by
  unfold section14MetricHalfRate
  have hD : exp (diagonal (fun i : Triplet => -b i)) =
      diagonal (fun i => Real.exp (-b i)) := by
    let d (i : Triplet) := -b i
    have hp : exp d = fun i => Real.exp (-b i) := by
      rw [Pi.exp_def]
      funext i
      exact congrFun Real.exp_eq_exp_ℝ (d i) |>.symm
    exact (Matrix.exp_diagonal d).trans (congrArg Matrix.diagonal hp)
  simp only [hD,Matrix.smul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
    smul_eq_mul,section14ExpFD_diagonal,section14ExpDivDiff,← Real.exp_eq_exp_ℝ]
  change (1/2:ℝ)*(Real.exp (-b i) *
    ((if 2*b i=2*b j then Real.exp (2*b i) else
      (Real.exp (2*b i)-Real.exp (2*b j))/(2*b i-2*b j))*(2*H i j)) * Real.exp (-b j)) = _
  by_cases hij : b i=b j
  · rw [if_pos hij,if_pos (by rw [hij]),hij]
    have hExp : Real.exp (-b j)*Real.exp (2*b j)*Real.exp (-b j)=1 := by
      rw [← Real.exp_add,← Real.exp_add,show -b j+2*b j+-b j=0 by ring,Real.exp_zero]
    linear_combination (H i j)*hExp
  · have h2 : 2*b i ≠ 2*b j := fun h => hij (by linarith only [h])
    rw [if_neg hij,if_neg h2]
    calc
      _ = (Real.exp (-b i)*(Real.exp (2*b i)-Real.exp (2*b j))*Real.exp (-b j))/
        (2*(b i-b j))*H i j := by
          field_simp [sub_ne_zero.mpr hij,sub_ne_zero.mpr h2] <;> ring
      _ = _ := by rw [section14RealTelescope]; field_simp [sub_ne_zero.mpr hij] <;> ring

noncomputable def section14CompactRate (c : ℝ) (b : Triplet → ℝ) (H : Section14Mat ℝ) :
    Section14Mat ℂ :=
  section14ExpFD (diagonal (fun i => Complex.I*((c*b i:ℝ):ℂ)))
    ((Complex.I*(c:ℂ)) • H.map Complex.ofReal)

private theorem section14ComplexDifference_norm (c a b : ℝ) :
    ‖Complex.exp (Complex.I*((c*a:ℝ):ℂ))-Complex.exp (Complex.I*((c*b:ℝ):ℂ))‖ =
      2*|Real.sin (c*(a-b)/2)| := by
  have hArg : Complex.I*((c*b:ℝ):ℂ)+Complex.I*((c*(a-b):ℝ):ℂ) =
      Complex.I*((c*a:ℝ):ℂ) := by push_cast; ring
  have he := Complex.exp_add (Complex.I*((c*b:ℝ):ℂ)) (Complex.I*((c*(a-b):ℝ):ℂ))
  rw [hArg] at he
  rw [he,← mul_sub_one]
  rw [norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem section14CompactRate_exact (c : ℝ) (hc : c ≠ 0)
    (b : Triplet → ℝ) (H : Section14Mat ℝ) (i j : Triplet) :
    ‖section14CompactRate c b H i j‖^2/c^2 =
      (Real.sinc (c*(b i-b j)/2))^2*(H i j)^2 := by
  unfold section14CompactRate
  rw [section14ExpFD_diagonal]
  let t (i : Triplet) := Complex.I*((c*b i:ℝ):ℂ)
  change ‖section14ExpDivDiff (t i) (t j)*((Complex.I*(c:ℂ))*(H i j:ℂ))‖^2/c^2 = _
  have hScale : ‖(Complex.I*(c:ℂ))*(H i j:ℂ)‖ = |c| * |H i j| := by
    simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul]
  by_cases hij : b i=b j
  · have ht : t i=t j := by simp only [t,hij]
    have hNorm : ‖exp (t j)‖ = 1 := by
      rw [← Complex.exp_eq_exp_ℂ]
      exact Complex.norm_exp_I_mul_ofReal (c*b j)
    rw [section14ExpDivDiff,if_pos ht,norm_mul,hScale]
    rw [ht,hNorm]
    simp only [one_mul,hij,sub_self,mul_zero,zero_div,Real.sinc_zero,one_pow]
    rw [mul_pow,sq_abs,sq_abs]
    field_simp [hc] <;> ring
  · have hΔ : b i-b j ≠ 0 := sub_ne_zero.mpr hij
    have hd : t i-t j = Complex.I*((c*(b i-b j):ℝ):ℂ) := by
      unfold t
      push_cast
      ring
    have hcd : c*(b i-b j) ≠ 0 := mul_ne_zero hc hΔ
    have ht : t i ≠ t j := by
      apply sub_ne_zero.mp
      rw [hd]
      exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hcd)
    have hnormD : ‖t i-t j‖ = |c| * |b i-b j| := by
      rw [hd]
      simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul,abs_mul]
    have hDif : ‖exp (t i)-exp (t j)‖ = 2*|Real.sin (c*(b i-b j)/2)| := by
      rw [← Complex.exp_eq_exp_ℂ]
      exact section14ComplexDifference_norm c (b i) (b j)
    have hArg : c*(b i-b j)/2 ≠ 0 := div_ne_zero hcd (by norm_num)
    rw [section14ExpDivDiff,if_neg ht,norm_mul,norm_div,hScale,hDif,hnormD,Real.sinc_of_ne_zero hArg]
    simp only [mul_pow,div_pow,sq_abs]
    field_simp [hc,hΔ] <;> ring

#print axioms section14MetricHalfRate_exact
#print axioms section14CompactRate_exact
end SAQG.Quantum
