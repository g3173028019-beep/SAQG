import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! §19's reference continuous edge, after triangular slicing of the
two exposure intervals. The actual measured residual need not have
a gap above y₀ or a bounded density there. Its scaled contribution
tends to zero just because it has no mass at the bottom atom. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory
open scoped Interval Topology
noncomputable section
set_option maxHeartbeats 1050000

theorem continuous_edge_triangle_factor (ε : ℝ) (_hε : 0<ε) :
    (∫ u in (0:ℝ)..(ε/4),Real.sqrt (ε-4*u)/2)=
      ε^(3/2:ℝ)/12 := by
  have h : (∫ u in (0:ℝ)..(ε/4),(ε-4*u)^(1/2:ℝ))=
      (4:ℝ)⁻¹*(∫ u in (0:ℝ)..ε,u^(1/2:ℝ)) := by
    have e := intervalIntegral.integral_comp_sub_mul
      (a:=0) (b:=ε/4) (f:=fun u : ℝ => u^(1/2:ℝ)) (show (4:ℝ)≠0 by norm_num) ε
    rw [show ε-4*(ε/4)=0 by ring,mul_zero,sub_zero,smul_eq_mul] at e
    exact e
  simp_rw [Real.sqrt_eq_rpow]
  rw [intervalIntegral.integral_div,h,integral_rpow (Or.inl (by norm_num : (-1:ℝ)<1/2))]
  rw [show (1/2:ℝ)+1=3/2 by norm_num,Real.zero_rpow (by norm_num : (3/2:ℝ)≠0),sub_zero]
  ring

def residualEdgeRatio (y₀ ε y : ℝ) : ℝ :=
  (max 0 (1-4*(y-y₀)/ε))^(3/2:ℝ)

theorem residual_edge_ratio_tends_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    (y₀ : ℝ) (support : ∀ᵐ y ∂μ,y₀<y) :
    Tendsto (fun ε => ∫ y,residualEdgeRatio y₀ ε y ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hAbove : ∀ᶠ ε in 𝓝[>] (0:ℝ),0<ε := self_mem_nhdsWithin
  have hMain := tendsto_integral_filter_of_dominated_convergence
    (μ:=μ) (l:=𝓝[>] (0:ℝ)) (F:=fun ε y => residualEdgeRatio y₀ ε y) (f:=fun _ : ℝ => (0:ℝ)) (fun _ : ℝ => (1:ℝ))
  have hMeas : ∀ᶠ ε in 𝓝[>] (0:ℝ),AEStronglyMeasurable (residualEdgeRatio y₀ ε) μ := by
    apply Filter.Eventually.of_forall
    intro ε
    unfold residualEdgeRatio
    have hC : Continuous (fun y : ℝ => max 0 (1-4*(y-y₀)/ε)) := by fun_prop
    exact ((Real.continuous_rpow_const (by norm_num : (0:ℝ)≤3/2)).comp hC).aestronglyMeasurable
  have hBound : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᵐ y ∂μ,‖residualEdgeRatio y₀ ε y‖≤1 := by
    filter_upwards [hAbove] with ε hε
    filter_upwards [support] with y hy
    let z := max 0 (1-4*(y-y₀)/ε)
    have hz : 0≤z := le_max_left _ _
    have hz' : z≤1 := max_le zero_le_one (by
      have he : 0≤4*(y-y₀)/ε := by positivity [sub_pos.mpr hy]
      linarith)
    change ‖z^(3/2:ℝ)‖≤1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hz _)]
    exact Real.rpow_le_one hz hz' (by norm_num)
  have hLim : ∀ᵐ y ∂μ,Tendsto (fun ε => residualEdgeRatio y₀ ε y) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    filter_upwards [support] with y hy
    have hδ : ∀ᶠ ε in 𝓝[>] (0:ℝ),ε<4*(y-y₀) := by
      have h0 : ∀ᶠ ε in 𝓝 (0:ℝ),ε<4*(y-y₀) := Iio_mem_nhds (by positivity [sub_pos.mpr hy])
      exact h0.filter_mono nhdsWithin_le_nhds
    have he : ∀ᶠ ε in 𝓝[>] (0:ℝ),residualEdgeRatio y₀ ε y=0 := by
      filter_upwards [hAbove,hδ] with ε hε hlt
      have hq : 1<4*(y-y₀)/ε := (lt_div_iff₀ hε).2 (by simpa only [one_mul] using hlt)
      unfold residualEdgeRatio
      rw [max_eq_left_of_lt (sub_neg.mpr hq),Real.zero_rpow (by norm_num : (3/2:ℝ)≠0)]
    exact tendsto_const_nhds.congr' (he.mono (fun _ h => h.symm))
  simpa only [integral_zero] using hMain hMeas hBound (integrable_const (1:ℝ)) hLim

def reducedContinuousAxial (μ : Measure ℝ) (M p₀ y₀ x ε : ℝ) : ℝ :=
  (M/(96*Real.pi))*Real.sqrt (4*(y₀+x)+ε)*ε^(3/2:ℝ)*
    (p₀+(1-p₀)*(∫ y,residualEdgeRatio y₀ ε y ∂μ))

theorem reducedContinuousAxial_edge_coefficient (μ : Measure ℝ) [IsFiniteMeasure μ]
    (M p₀ y₀ x : ℝ) (support : ∀ᵐ y ∂μ,y₀<y) :
    Tendsto (fun ε => reducedContinuousAxial μ M p₀ y₀ x ε/ε^(3/2:ℝ))
      (𝓝[>] (0:ℝ)) (𝓝 (M*p₀*Real.sqrt (4*(y₀+x))/(96*Real.pi))) := by
  let F := fun ε => p₀+(1-p₀)*(∫ y,residualEdgeRatio y₀ ε y ∂μ)
  have hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 p₀) := by
    have ht := ((residual_edge_ratio_tends_zero μ y₀ support).const_mul (1-p₀)).const_add p₀
    simpa only [F,mul_zero,add_zero] using ht
  have hS : Tendsto (fun ε => Real.sqrt (4*(y₀+x)+ε)) (𝓝[>] (0:ℝ)) (𝓝 (Real.sqrt (4*(y₀+x)))) := by
    have h : Continuous (fun ε : ℝ => Real.sqrt (4*(y₀+x)+ε)) :=
      Real.continuous_sqrt.comp (continuous_const.add continuous_id)
    have H : ContinuousWithinAt (fun ε : ℝ => Real.sqrt (4*(y₀+x)+ε)) (Ioi 0) 0 :=
      h.continuousAt.continuousWithinAt
    simpa only [ContinuousWithinAt,add_zero] using H
  have hL := (hS.const_mul (M/(96*Real.pi))).mul hF
  have e : M/(96*Real.pi)*Real.sqrt (4*(y₀+x))*p₀=
      M*p₀*Real.sqrt (4*(y₀+x))/(96*Real.pi) := by ring
  rw [←e]
  apply hL.congr'
  filter_upwards [show ∀ᶠ ε in 𝓝[>] (0:ℝ),0<ε from self_mem_nhdsWithin] with ε hε
  unfold reducedContinuousAxial F
  field_simp [(Real.rpow_pos_of_pos hε (3/2:ℝ)).ne']

#print axioms continuous_edge_triangle_factor
#print axioms residual_edge_ratio_tends_zero
#print axioms reducedContinuousAxial_edge_coefficient
end
end SAQG.Full.Dynamics.Fractions
