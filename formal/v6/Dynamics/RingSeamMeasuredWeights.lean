import Dynamics.RingSeamOpenFamily

/-! An intrinsic neighborhood criterion for the *actual* mixed axial
spectral measure: arbitrary redistribution inside a narrow squared-mass
window, plus a small outgoing fraction. No measurable choice of moving
eigenvectors is assumed. -/
noncomputable section
open Set Filter MeasureTheory SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics

private theorem exp_difference_gap (t y q δ : ℝ) (ht : 0 ≤ t) (hy : δ ≤ y) (hq : δ ≤ q) :
    ‖Real.exp (-t*y)-Real.exp (-t*q)‖ ≤ (t*|y-q|)*Real.exp (-t*δ) := by
  rw [Real.norm_eq_abs]
  wlog h : q ≤ y generalizing y q
  · rw [abs_sub_comm (Real.exp _),abs_sub_comm y]
    exact this q y hq hy (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 h)]
  rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 (by
    nlinarith [mul_nonneg ht (sub_nonneg.2 h)])))]
  rw [show -t*y = -t*q+(-(t*(y-q))) by ring,Real.exp_add]
  calc
    _ = Real.exp (-t*q)*(1-Real.exp (-(t*(y-q)))) := by ring
    _ ≤ Real.exp (-t*q)*(t*(y-q)) := by
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(t*(y-q)))])
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
        nlinarith [mul_nonneg ht (sub_nonneg.2 hq)])) (by positivity)

private theorem exp_difference_tail (t y q δ : ℝ) (ht : 0 ≤ t) (hy : δ ≤ y) (hq : δ ≤ q) :
    ‖Real.exp (-t*y)-Real.exp (-t*q)‖ ≤ 2*Real.exp (-t*δ) := by
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,two_mul]
  exact add_le_add (Real.exp_le_exp.2 (by nlinarith [mul_nonneg ht (sub_nonneg.2 hy)]))
    (Real.exp_le_exp.2 (by nlinarith [mul_nonneg ht (sub_nonneg.2 hq)]))

theorem axialMeasuredHeat_nearMassWindow
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SpectralPort ι)
    (x a b δ m d η : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hm : 0 < m)
    (hmg : δ ≤ m^2) (hw : 0 ≤ d) (hη : 0 ≤ η) (hg : ∀ i, δ ≤ S.mass i^2)
    (hsmall : (axialGapMeasure S x a b).real {y | d < |y-m^2|} ≤ (a*b)*η) :
    let P := seamHeatScale (loadedAxialHeat S x a b δ ha hb hd hg) (1/(a*b)) (by positivity)
    seamHeatDistanceBound P (kineticPairHeat m hm) (δ/2) (d*(2/δ)+2*η) := by
  intro P t ht
  let μ := axialGapMeasure S x a b
  let T := {y : ℝ | d < |y-m^2|}
  have hT : MeasurableSet T := measurableSet_lt measurable_const (by fun_prop)
  have hμ : μ.real univ=a*b := by
    simp only [μ,measureReal_def,axialGapMeasure_mass,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofReal hb.le]
  let I := fun y : ℝ => Real.exp (-t*y)-Real.exp (-t*m^2)
  have hI : Integrable I μ :=
    (axialHeat_integrable_atom S x a b δ t ht.le hg).sub (integrable_const _)
  let A := t*d*Real.exp (-t*δ)
  let B := 2*Real.exp (-t*δ)
  have hJ : Integrable (fun y : ℝ => A+T.indicator (fun _ => B) y) μ :=
    (integrable_const A).add ((integrable_const B).indicator hT)
  have hIle : ∀ᵐ y ∂μ, ‖I y‖ ≤ A+T.indicator (fun _ => B) y := by
    filter_upwards [axialGapMeasure_gap S x a b δ hg] with y hy
    by_cases hy' : y ∈ T
    · rw [Set.indicator_of_mem hy']
      exact (exp_difference_tail _ _ _ _ ht.le hy hmg).trans
        (le_add_of_nonneg_left (by unfold A; positivity))
    · rw [Set.indicator_of_notMem hy',add_zero]
      have hN : |y-m^2| ≤ d := le_of_not_gt hy'
      exact (exp_difference_gap _ _ _ _ ht.le hy hmg).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN ht.le) (Real.exp_pos _).le)
  have hIint : ‖∫ y, I y ∂μ‖ ≤ (a*b)*(A+η*B) := by
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ y : ℝ, A+T.indicator (fun _ => B) y ∂μ := integral_mono_ae hI.norm hJ hIle
      _ = (a*b)*A + μ.real T*B := by
        rw [integral_add (integrable_const A) ((integrable_const B).indicator hT),integral_indicator hT,
          integral_const,integral_const,hμ]
        simp only [smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ B by unfold B; positivity)
        change μ.real T*B ≤ _ at hh
        nlinarith
  have hP : P.H t-(kineticPairHeat m hm).H t = (1/(a*b)) * ∫ y, I y ∂μ := by
    unfold P seamHeatScale loadedAxialHeat kineticPairHeat pointRingHeat I
    dsimp only
    rw [integral_sub (axialHeat_integrable_atom S x a b δ t ht.le hg) (integrable_const _),
      integral_const,hμ]
    change _ = _
    rw [show -t*m^2=-(m^2)*t by ring]
    unfold axialHeat
    field_simp [ha.ne',hb.ne']
    ring
  have hp := (mul_pos ha hb).ne'
  rw [hP,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/(a*b))]
  calc
    _ ≤ (1/(a*b))*((a*b)*(A+η*B)) := mul_le_mul_of_nonneg_left hIint (by positivity)
    _ = A+η*B := by field_simp [hp]
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_right (show δ*t/2 ≤ Real.exp (δ*t/2) by
        linarith [Real.add_one_le_exp (δ*t/2)]) (Real.exp_pos (-(δ*t/2))).le
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
      have hfall : t*Real.exp (-(δ*t/2)) ≤ 2/δ := (le_div_iff₀ hd).2 (by nlinarith)
      have hA : A ≤ (d*(2/δ))*Real.exp (-(δ/2)*t) := by
        unfold A
        rw [show -t*δ = -(δ*t/2)+ -(δ/2)*t by ring,Real.exp_add]
        calc
          _ = (d*(t*Real.exp (-(δ*t/2))))*Real.exp (-(δ/2)*t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfall hw) (Real.exp_pos _).le
      have hB : η*B ≤ (2*η)*Real.exp (-(δ/2)*t) := by
        unfold B
        rw [← mul_assoc,mul_comm η 2]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hd.le ht.le])) (by positivity)
      rw [add_mul]
      exact add_le_add hA hB

#print axioms axialMeasuredHeat_nearMassWindow
end SAQG.Full.Dynamics
