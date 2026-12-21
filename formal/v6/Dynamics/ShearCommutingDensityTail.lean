import Dynamics.ShearCommutingDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §15.2–3: the actual diagonal per-level rho approaches its printed
constant. The cutoff is chosen above every true loaded mass, then DCT
is applied on the original finite rectangular exposure. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology Interval BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 580000

private theorem commuting_density_kernel_tendsto (y : ℝ) :
    Tendsto (fun s=>commutingDensityElement s y) atTop (𝓝 1) := by
  have L := (tendsto_const_nhds (x:=4*y)).div_atTop (tendsto_id : Tendsto (fun s : ℝ=>s) atTop atTop)
  have M : Tendsto (fun s : ℝ=>1-4*y/s) atTop (𝓝 1) := by
    simpa only [sub_zero,id_eq] using (tendsto_const_nhds (x:=(1:ℝ))).sub L
  have N := (Real.continuous_sqrt.continuousAt.tendsto.comp M).inv₀ (by norm_num : Real.sqrt 1≠0)
  apply (show Tendsto (fun s : ℝ => (Real.sqrt (1-4*y/s))⁻¹) atTop (𝓝 1) from by
    simpa only [Function.comp_def,Real.sqrt_one,inv_one] using N).congr'
  filter_upwards [eventually_gt_atTop (4*y)] with s S
  exact (ite_eq_left S).symm

theorem commuting_density_actual_rectangle_tail (y a b : ℝ)
    (Y : 0<y) (A : 0≤a) (B : 0≤b) :
    Tendsto (fun s=>∫ u in (0:ℝ)..a,∫ v in (0:ℝ)..b,commutingDensityElement s (y+u+v))
      atTop (𝓝 (a*b)) := by
  let U := y+a+b
  have U0 : 0<U := by unfold U; linarith
  let μ := exposureMeasure a b
  let _ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  let F (s : ℝ) (q : ℝ×ℝ) := commutingDensityElement s (y+q.1+q.2)
  have M (s : ℝ) : Measurable (F s) := by
    unfold F commutingDensityElement
    apply Measurable.ite
    · exact measurableSet_lt (by fun_prop) measurable_const
    · fun_prop
    · exact measurable_const
  have bound (s : ℝ) (S : 8*U≤s) : ∀ᵐ q ∂μ, ‖F s q‖≤(2:ℝ) := by
    filter_upwards [exposure_support_inner a b] with q Q
    have y0 : 0<y+q.1+q.2 := by linarith [Q.1.1,Q.2.1]
    have y1 : y+q.1+q.2≤U := by unfold U; linarith [Q.1.2,Q.2.2]
    have s0 : 0<s := by linarith
    have V : 4*(y+q.1+q.2)<s := by linarith
    have D : 4*(y+q.1+q.2)/s≤1/2 := (div_le_iff₀ s0).2 (by linarith)
    have R : (1/2:ℝ)≤Real.sqrt (1-4*(y+q.1+q.2)/s) := by
      apply (Real.le_sqrt (show (0:ℝ)≤1/2 by norm_num) (by linarith)).2
      linarith
    unfold F commutingDensityElement
    rw [ite_eq_left V,Real.norm_eq_abs,abs_of_pos (inv_pos.2 (half_pos zero_lt_one |>.trans_le R))]
    exact (inv_anti₀ (by norm_num : (0:ℝ)<1/2) R).trans_eq (by norm_num)
  have J := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=F)
    (f:=fun _ => (1:ℝ)) (bound:=fun _=>2)
    (.of_forall fun s=>(M s).aestronglyMeasurable)
    ((eventually_ge_atTop (8*U)).mono bound) (integrable_const _)
    (.of_forall fun q=>commuting_density_kernel_tendsto (y+q.1+q.2))
  have C : (∫ _ : ℝ×ℝ,(1:ℝ) ∂μ)=a*b := by
    rw [integral_const,smul_eq_mul,mul_one,measureReal_def]
    unfold μ exposureMeasure
    rw [←univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ,
      Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal A,ENNReal.toReal_ofReal B]
  rw [C] at J
  apply J.congr'
  filter_upwards [eventually_ge_atTop (8*U)] with s S
  have I : Integrable (F s) μ := (integrable_const (2:ℝ)).mono' (M s).aestronglyMeasurable (bound s S)
  unfold μ exposureMeasure at *
  rw [integral_prod _ I,intervalIntegral.integral_of_le A]
  apply integral_congr_ae
  exact .of_forall fun u=> (intervalIntegral.integral_of_le B).symm

theorem commuting_each_physical_level_density_tail (M y a b : ℝ)
    (Y : 0<y) (A : 0≤a) (B : 0≤b) :
    Tendsto (fun s=>(M/(8*Real.pi))*(∫ u in (0:ℝ)..a,∫ v in (0:ℝ)..b,
      commutingDensityElement s (y+u+v))) atTop (𝓝 (M*a*b/(8*Real.pi))) := by
  convert (commuting_density_actual_rectangle_tail y a b Y A B).const_mul (M/(8*Real.pi)) using 1
  congr 1
  ring

#print axioms commuting_each_physical_level_density_tail
end
end SAQG.Full.Dynamics
