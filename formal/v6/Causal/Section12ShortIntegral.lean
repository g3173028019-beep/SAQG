import Causal.Section12LateralRate
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
/-! The true O(δ²) error bound and sign, with the second returning leg
allowed to depend on BOTH its traversal parameter and the full width. -/
namespace SAQG.Causal.Section12
open MeasureTheory Set Filter
open scoped Topology Interval
noncomputable section
set_option maxHeartbeats 450000

theorem short_integral_quadratic (f : ℝ×ℝ→ℝ) (C : ContDiffAt ℝ 1 f (0,0)) :
    ∃ K : ℝ, 0≤K ∧ ∃ ε : ℝ, 0<ε ∧ ∀ δ : ℝ, 0≤δ→δ<ε→
      |(∫ s in (0:ℝ)..δ, f (δ,s))-δ*f (0,0)|≤K*δ^2 := by
  obtain ⟨K,t,ht,hf⟩ := C.exists_lipschitzOnWith
  obtain ⟨ε,he,B⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨K,K.coe_nonneg,ε,he,?_⟩
  intro δ z b
  have D (s : ℝ) (w : s∈Icc 0 δ) : dist (δ,s) (0,0)=δ := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp [abs_of_nonneg z,abs_of_nonneg w.1,max_eq_left w.2]
  have M (s : ℝ) (w : s∈Icc 0 δ) : (δ,s)∈t := by apply B;change dist (δ,s) (0,0)<ε;rw [D s w];exact b
  have O : ((0,0):ℝ×ℝ)∈t := mem_of_mem_nhds ht
  have cc : ContinuousOn (fun s : ℝ=>f (δ,s)) (Icc 0 δ) :=
    hf.continuousOn.comp ((continuous_const.prodMk continuous_id).continuousOn) M
  have Di := cc.intervalIntegrable_of_Icc z (μ:=volume)
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=δ)
    (f:=fun s => f (δ,s)-f (0,0)) (C:=(K:ℝ)*δ) (by
      intro s w
      rw [uIoc_of_le z] at w
      have n : s ∈ Icc 0 δ := ⟨w.1.le,w.2⟩
      have T := hf.dist_le_mul (δ,s) (M s n) (0,0) O
      rw [D s n,Real.dist_eq] at T;exact T)
  rw [intervalIntegral.integral_sub Di intervalIntegrable_const,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,abs_of_nonneg z,Real.norm_eq_abs] at H
  exact H.trans_eq (by ring)

theorem short_integral_positive (f : ℝ×ℝ→ℝ) (C : ContDiffAt ℝ 1 f (0,0)) (P : 0<f (0,0)) :
    ∃ ε : ℝ, 0<ε ∧ ∀ δ : ℝ, 0<δ→δ<ε→0<(∫ s in (0:ℝ)..δ, f (δ,s)) := by
  obtain ⟨K,k,ε,h,t⟩:=short_integral_quadratic f C
  have n : 0<K+1 := by linarith
  refine ⟨min ε (f (0,0)/(K+1)),lt_min h (div_pos P n),?_⟩
  intro δ z b
  obtain ⟨d,e⟩ := lt_min_iff.mp b
  have g := (abs_le.mp (t δ z.le d)).1
  have E := (lt_div_iff₀ n).mp e
  nlinarith [mul_lt_mul_of_pos_left E z]

#print axioms short_integral_quadratic
#print axioms short_integral_positive
end
end SAQG.Causal.Section12
