import Gravity.Section08ActualNormalizedMetricTransfer
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! True normalized smooth inverse on a working physical collar,
extended only outside that collar. Its secants and tangent norm
are controlled by the actual quadratic chart and the frozen frame. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 700

theorem original_actual_normalized_inverse_on_working_collar
    (γ : Connection Coord) (c : Coord) (r : ℝ) (hr : 0<r) (small : ‖γ‖*r≤1/4)
    (J : Coord≃L[ℝ]Coord) (normJ : ‖(J : Coord→L[ℝ]Coord)‖≤3/2) :
    ∃ Ξ : Coord→Coord,
      let f := quadraticMetricChart γ c ∘ J.symm
      ContDiff ℝ ∞ Ξ ∧ Ξ c=0 ∧
      (∀ y∈closedBall c (r/4), f (Ξ y)=y) ∧
      (∀ y∈closedBall c (r/4),∀ z∈closedBall c (r/4),‖Ξ y-Ξ z‖≤2*‖y-z‖) ∧
      (∀ y∈closedBall c (r/4),‖Ξ y‖≤2*‖y-c‖) ∧
      (∀ y∈ball c (r/4),‖fderiv ℝ Ξ y‖≤2 ∧
        (fderiv ℝ f (Ξ y)).comp (fderiv ℝ Ξ y)=ContinuousLinearMap.id ℝ Coord ∧
        Function.Surjective (fderiv ℝ Ξ y)) := by
  obtain ⟨Ψ,zero,inv,smooth,close⟩ := original_actual_normal_inverse_on_physical_ball γ c r hr small
  let f := quadraticMetricChart γ c ∘ J.symm
  let q := fun y=>J (Ψ y)
  have sq : ContDiffOn ℝ ∞ q (ball c (r/2)) := by
    intro y hy
    exact (((J : Coord→L[ℝ]Coord).contDiff.contDiffAt).comp y (smooth y hy)).contDiffWithinAt
  obtain ⟨Ξ,cΞ,eq,_,_⟩ := original_smooth_local_object_compact_extension (ball c (r/2)) (closedBall c (r/4))
    isOpen_ball (isCompact_closedBall c (r/4)) (closedBall_subset_ball (by linarith only [hr])) q ∞ le_rfl sq
  have cp : c∈closedBall c (r/4) := mem_closedBall_self (by positivity)
  have z : Ξ c=0 := by rw [eq cp]; change J (Ψ c)=0; rw [zero,map_zero]
  have E (y : Coord) (hy : y∈closedBall c (r/4)) : f (Ξ y)=y := by
    rw [eq hy]
    change quadraticMetricChart γ c (J.symm (J (Ψ y)))=y
    rw [J.symm_apply_apply]
    exact (inv y (closedBall_subset_closedBall (by linarith only [hr]) hy)).2
  have L (y : Coord) (hy : y∈closedBall c (r/4)) (z : Coord) (hz : z∈closedBall c (r/4)) :
      ‖Ξ y-Ξ z‖≤2*‖y-z‖ := by
    have Y := closedBall_subset_closedBall (show r/4≤r/2 by linarith only [hr]) hy
    have Z := closedBall_subset_closedBall (show r/4≤r/2 by linarith only [hr]) hz
    have W := close y Y z Z
    have M : ‖Ψ y-Ψ z‖≤(4/3:ℝ)*‖y-z‖ := by
      rw [show Ψ y-Ψ z=(Ψ y-Ψ z-(y-z))+(y-z) by abel]
      exact (norm_add_le _ _).trans ((add_le_add (W.trans (mul_le_mul_of_nonneg_right
        (show (4/3:ℝ)*(‖γ‖*r)≤1/3 by linarith only [small]) (norm_nonneg _))) le_rfl).trans_eq (by ring))
    rw [eq hy,eq hz]
    change ‖J (Ψ y)-J (Ψ z)‖≤_
    rw [←map_sub]
    calc
      _≤‖(J : Coord→L[ℝ]Coord)‖*‖Ψ y-Ψ z‖ := (J : Coord→L[ℝ]Coord).le_opNorm _
      _≤(3/2:ℝ)*((4/3:ℝ)*‖y-z‖) := mul_le_mul normJ M (norm_nonneg _) (by norm_num)
      _=_ := by ring
  refine ⟨Ξ,cΞ,z,E,L,fun y hy=>by simpa only [z,sub_zero] using L y hy c cp,?_⟩
  intro y hy
  have N : ‖fderiv ℝ Ξ y‖≤2 := by
    apply norm_fderiv_le_of_lip' ℝ (by norm_num)
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx
    exact L x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
  have fc : ContDiff ℝ ∞ f := (quadraticMetricChart_smooth _ _ _).comp (J.symm : Coord→L[ℝ]Coord).contDiff
  have DF := (fc.differentiable (by simp) (Ξ y)).hasFDerivAt.comp y (cΞ.differentiable (by simp) y).hasFDerivAt
  have idE : (f ∘ Ξ) =ᶠ[𝓝 y] id := by
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx
    exact E x (ball_subset_closedBall hx)
  have d := (DF.congr_of_eventuallyEq idE.symm).unique (hasFDerivAt_id y)
  refine ⟨N,d,LinearMap.injective_iff_surjective.mp (fun u v ev=>?_ )⟩
  have w (v : Coord) : (fderiv ℝ f (Ξ y)) ((fderiv ℝ Ξ y) v)=v :=
    congrArg (fun L : Coord→L[ℝ]Coord=>L v) d
  exact (w u).symm.trans ((congrArg (fderiv ℝ f (Ξ y)) ev).trans (w v))

#print axioms original_actual_normalized_inverse_on_working_collar
end
end SAQG.Sections.Gravity.ReggeInterpolation
