import Dynamics.Section16PoleTracePositive
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual collective absorption tends to Mab/(8π) using the common
finite loaded-mass ceiling of the true exposed law. This is the
clamped transmitted-pole spectrum, not the released inverse density
nor the unequal-free-pair spectrum. -/
namespace SAQG.Full.Dynamics.Section16PoleTail
open Set MeasureTheory Filter SAQG.Quantum
open Section16PoleOnset Section16PoleTracePositive Section16RampMeasure Section16ScalarCut
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1300000

def absorptionFactor (s y : ℝ) : ℝ :=
  if 4*y<s then (Real.sqrt (1-4*y/s))⁻¹ else 0

theorem exact_scaled_cut (s y : ℝ) (hs : 0<s) :
    absorptionFactor s y=(Real.sqrt s/2)*cut (s/4) y := by
  by_cases h : 4*y<s
  · have hy : 0<s/4-y := by linarith
    have he : 1-4*y/s=4*(s/4-y)/s := by field_simp [hs.ne']
    have h4 : Real.sqrt (4:ℝ)=2 := by norm_num
    rw [absorptionFactor,ite_eq_left h,cut,ite_eq_left (by linarith : y<s/4),he,
      Real.sqrt_div (by positivity),Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),h4,
      show -(1:ℝ)/2= -((1:ℝ)/2) by ring,Real.rpow_neg hy.le,← Real.sqrt_eq_rpow]
    rw [inv_div,← div_eq_mul_inv,div_div]
  · have hn : ¬y<s/4 := fun e => h (by linarith)
    rw [absorptionFactor,ite_eq_right h,cut,ite_eq_right hn,mul_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_pole_exact_normalized_absorption (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0≤δ) (hs : 0<s) (hg : ∀ i, δ≤S.mass i^2) :
    poleTraceDensity S M x a b hx ha hb s =
      (M/(8*Real.pi))*(∫ y, absorptionFactor s y ∂axialGapMeasure S x a b) := by
  rw [original_pole_absorption_positive_average S M x a b δ s hx ha hb hd hs hg]
  simp_rw [exact_scaled_cut s _ hs]
  rw [integral_const_mul]
  field_simp [Real.pi_ne_zero]
  ring

theorem actual_pole_absorption_tail (S : SpectralPort ι) (M x a b δ : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0≤δ) (hg : ∀ i, δ≤S.mass i^2) :
    Tendsto (poleTraceDensity S M x a b hx ha hb) atTop (𝓝 (M*a*b/(8*Real.pi))) := by
  let μ := axialGapMeasure S x a b
  let U := upperGap S (x+a+b)
  have hU : 0≤U := by unfold U upperGap; positivity
  have hP (s : ℝ) (hs : 8*U+1<s) : 0<s := by linarith
  have hDom (s y : ℝ) (hS : 8*U+1<s) (hy : y≤U) :
      4*y<s ∧ 1/2≤1-4*y/s := by
    refine ⟨by linarith,?_⟩
    have hL : 4*y/s≤1/2 := (div_le_iff₀ (hP s hS)).2 (by linarith)
    linarith
  have hT (y : ℝ) (hy : y≤U) : Tendsto (fun s=>absorptionFactor s y) atTop (𝓝 1) := by
    have H₀ := (tendsto_const_nhds (x:=(4*y))).div_atTop tendsto_id
    have H₁ : Tendsto (fun s : ℝ=>1-4*y/s) atTop (𝓝 1) := by
      simpa only [sub_zero,id_eq] using (tendsto_const_nhds (x:=(1:ℝ))).sub H₀
    have H₂ : Tendsto (fun s : ℝ=>(Real.sqrt (1-4*y/s))⁻¹) atTop (𝓝 1) := by
      simpa only [Real.sqrt_one,inv_one,Function.comp_apply] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp H₁).inv₀ (by norm_num : Real.sqrt 1≠0)
    refine H₂.congr' ?_
    filter_upwards [eventually_gt_atTop (8*U+1)] with s hs
    exact (ite_eq_left (hDom s y hs hy).1).symm
  have hμ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hBound : ∀ᶠ s : ℝ in atTop, ∀ᵐ y ∂μ, ‖absorptionFactor s y‖≤2 := by
    filter_upwards [eventually_gt_atTop (8*U+1)] with s hs
    filter_upwards [axialGapMeasure_upper S x a b hx ha hb] with y hy
    have hD := hDom s y hs hy
    have hp : 0<1-4*y/s := by linarith [hD.2]
    have hLo : 1/2≤Real.sqrt (1-4*y/s) := by
      have hS := Real.sq_sqrt hp.le
      have hN := Real.sqrt_nonneg (1-4*y/s)
      by_contra! H
      nlinarith [mul_nonneg (show 0≤Real.sqrt (1-4*y/s) by positivity)
        (show 0≤1/2-Real.sqrt (1-4*y/s) by linarith)]
    rw [absorptionFactor,ite_eq_left hD.1,Real.norm_of_nonneg (by positivity)]
    exact (inv_anti₀ (by norm_num) hLo).trans_eq (by norm_num)
  have HM (s : ℝ) : Measurable (absorptionFactor s) := by
    unfold absorptionFactor
    exact Measurable.ite ((continuous_const.mul continuous_id).measurable measurableSet_Iio)
      (by fun_prop) measurable_const
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=fun s y=>absorptionFactor s y) (f:=fun _=>1) (fun _=>2)
    (.of_forall fun s=>(HM s).aestronglyMeasurable) hBound (integrable_const 2)
    ((axialGapMeasure_upper S x a b hx ha hb).mono hT)
  have HH : Tendsto (fun s=>(M/(8*Real.pi))*(∫ y, absorptionFactor s y ∂μ)) atTop
      (𝓝 ((M/(8*Real.pi))*(∫ _ : ℝ, (1:ℝ) ∂μ))) := tendsto_const_nhds.mul H
  have hh : (∫ _ : ℝ, (1:ℝ) ∂μ)=a*b := by
    rw [integral_const,smul_eq_mul,mul_one,Measure.real,show μ univ=
      ENNReal.ofReal a*ENNReal.ofReal b from axialGapMeasure_mass S x a b,
      ← ENNReal.ofReal_mul ha,ENNReal.toReal_ofReal (mul_nonneg ha hb)]
  rw [hh,show (M/(8*Real.pi))*(a*b)=M*a*b/(8*Real.pi) by ring] at HH
  refine HH.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  exact (actual_pole_exact_normalized_absorption S M x a b δ s hx ha hb hd hs hg).symm

theorem actual_pole_absorption_nonneg (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hM : 0≤M) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0≤δ) (hs : 0<s)
    (hg : ∀ i, δ≤S.mass i^2) :
    0≤poleTraceDensity S M x a b hx ha hb s := by
  rw [actual_pole_exact_normalized_absorption S M x a b δ s hx ha hb hd hs hg]
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro y
  unfold absorptionFactor
  split
  · positivity
  · exact le_rfl

theorem actual_positive_absorption_iff_actual_lower_gaps (S : SpectralPort ι)
    (M x a b δ s : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b)
    (hd : 0≤δ) (hs : 0<s) (hg : ∀ i, δ≤S.mass i^2) :
    0<poleTraceDensity S M x a b hx ha hb s ↔
      0<axialGapMeasure S x a b (Iio (s/4)) := by
  let μ := axialGapMeasure S x a b
  rw [actual_pole_exact_normalized_absorption S M x a b δ s hx ha hb hd hs hg]
  have hC : 0<M/(8*Real.pi) := by positivity
  have hP (y : ℝ) : 0≤absorptionFactor s y := by
    unfold absorptionFactor
    split
    · positivity
    · exact le_rfl
  have hI : Integrable (absorptionFactor s) μ := by
    change Integrable (fun y=>absorptionFactor s y) μ
    simp_rw [exact_scaled_cut s _ hs]
    exact (actual_collective_cut_integrable S x a b δ (s/4) hx ha hb hd hg).const_mul _
  have ES : Function.support (absorptionFactor s)=Iio (s/4) := by
    ext y
    constructor
    · intro hy
      by_contra h
      have h' : ¬4*y<s := fun h₁=>h (mem_Iio.2 (by linarith))
      exact hy (ite_eq_right h')
    · intro hy
      have h : 4*y<s := by linarith [mem_Iio.1 hy]
      have hp : 0<1-4*y/s := sub_pos.2 ((div_lt_iff₀ hs).2 (by simpa only [one_mul] using h))
      exact (show 0<absorptionFactor s y by
        rw [absorptionFactor,ite_eq_left h]
        exact inv_pos.2 (Real.sqrt_pos.2 hp)).ne'
  rw [mul_pos_iff_of_pos_left hC,integral_pos_iff_support_of_nonneg hP hI,ES]

theorem actual_pole_absorption_stays_positive_after_opening (S : SpectralPort ι)
    (M x a b δ s t : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b)
    (hd : 0≤δ) (hs : 0<s) (hst : s≤t) (hg : ∀ i, δ≤S.mass i^2)
    (h : 0<poleTraceDensity S M x a b hx ha hb s) :
    0<poleTraceDensity S M x a b hx ha hb t :=
  (actual_positive_absorption_iff_actual_lower_gaps S M x a b δ t hM hx ha hb hd
    (hs.trans_le hst) hg).2 <|
      ((actual_positive_absorption_iff_actual_lower_gaps S M x a b δ s hM hx ha hb hd hs hg).1 h).trans_le
        (measure_mono (Iio_subset_Iio (by linarith)))

#print axioms exact_scaled_cut
#print axioms actual_pole_exact_normalized_absorption
#print axioms actual_pole_absorption_tail
#print axioms actual_pole_absorption_nonneg
#print axioms actual_positive_absorption_iff_actual_lower_gaps
#print axioms actual_pole_absorption_stays_positive_after_opening
end
end SAQG.Full.Dynamics.Section16PoleTail
