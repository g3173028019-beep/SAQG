import Release.CentreCutoffDerivative
import Release.CentreTimeContinuity
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! A derivative on the dense physical mass-resolvent range. The bounded
frequency-times-resolvent symbol gives the genuine generator action there;
this does not identify the entire operator domain. -/
namespace SAQG.Release.CentreUnitaryCutoff
open Filter Set MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cutoff_uniform_on_each_state (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (hs : spectrum ℝ R ⊆ Icc 0 1) (hd : DenseRange R) (p : ℝ)
    (V : ℝ→H ≃ₗᵢ[ℂ]H)
    (hV : ∀ t x, Tendsto (fun n => cutoffEvolution R p (cutoffMesh n) t x) atTop (𝓝 (V t x)))
    (x : H) :
    TendstoUniformly (fun n t => cutoffEvolution R p (cutoffMesh n) t x) (fun t => V t x) atTop := by
  let U (n : ℕ) (t : ℝ) := cutoffEvolution R p (cutoffMesh n) t
  refine Metric.tendstoUniformly_iff.2 ?_
  intro ε hε
  obtain ⟨w,hw,⟨y,rfl⟩⟩ := Metric.dense_iff.1 hd x (ε/3) (by positivity)
  have hxy : dist (R y) x<ε/3 := hw
  have hT := (((tendsto_const_nhds (x:=2)).mul cutoffMesh_tendsto).mul
    (tendsto_const_nhds (x:=‖y‖)))
  simp only [mul_zero,zero_mul] at hT
  filter_upwards [hT.eventually (Iio_mem_nhds (show 0<ε/3 by positivity))] with n hn t
  have hD₁ : dist (V t x) (V t (R y)) = dist x (R y) := (V t).isometry.dist_eq _ _
  have hD₂ : dist (U n t (R y)) (U n t x)=dist (R y) x := by
    rw [dist_eq_norm,dist_eq_norm,←(U n t).map_sub]
    exact cutoffEvolution_isometric R hR p _ t (cutoffMesh_pos n) _
  have hD₃ := cutoff_unitary_range_error R hR hs p V hV n t y
  calc
    dist (V t x) (U n t x) ≤
        dist (V t x) (V t (R y))+
          (dist (V t (R y)) (U n t (R y))+dist (U n t (R y)) (U n t x)) :=
      (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _ < ε := by rw [hD₁,hD₂,dist_comm x]; linarith

theorem cutoff_generator_on_resolvent_range (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (hs : spectrum ℝ R ⊆ Icc 0 1) (hd : DenseRange R) (p : ℝ)
    (V : ℝ→H ≃ₗᵢ[ℂ]H)
    (hV : ∀ t x, Tendsto (fun n => cutoffEvolution R p (cutoffMesh n) t x) atTop (𝓝 (V t x)))
    (x : H) (t₀ : ℝ) :
    HasDerivAt (fun t => V t (R x)) ((-Complex.I) • V t₀ (weightedFrequencyOp R p x)) t₀ := by
  let U (n : ℕ) (t : ℝ) := cutoffEvolution R p (cutoffMesh n) t
  let y (n : ℕ) := (regularFrequencyOp R p (cutoffMesh n)*R) x
  let Y := weightedFrequencyOp R p x
  have hY : Tendsto y atTop (𝓝 Y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hh := (Real.continuous_sqrt.continuousAt.tendsto.comp
      (cutoffMesh_tendsto.const_mul (p^2+1))).const_mul 2
    have hh' := hh.mul (tendsto_const_nhds (x:=‖x‖))
    simp only [mul_zero,Real.sqrt_zero,zero_mul] at hh'
    refine squeeze_zero (fun _ => dist_nonneg) ?_ hh'
    intro n
    have hn : cutoffMesh n≤1 := by
      unfold cutoffMesh
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      exact (div_le_one hden).2 (by linarith)
    rw [dist_eq_norm]
    let D := regularFrequencyOp R p (cutoffMesh n)*R-weightedFrequencyOp R p
    change ‖D x‖≤_
    exact (D.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      (weightedFrequencyOp_estimate R hR hs p _ (cutoffMesh_pos n) hn) (norm_nonneg _))
  let f' (n : ℕ) (t : ℝ) : H := (-Complex.I) • U n t (y n)
  let g' (t : ℝ) : H := (-Complex.I) • V t Y
  have hUnif := cutoff_uniform_on_each_state R hR hs hd p V hV Y
  have hD : TendstoUniformly f' g' atTop := by
    refine Metric.tendstoUniformly_iff.2 ?_
    intro ε hε
    filter_upwards [
      Metric.tendstoUniformly_iff.1 hUnif (ε/2) (by positivity),
      (tendsto_iff_dist_tendsto_zero.mp hY).eventually
        (Iio_mem_nhds (show 0<ε/2 by positivity))] with n hu hy t
    have h₁ : dist (U n t Y) (U n t (y n))=dist Y (y n) := by
      rw [dist_eq_norm,dist_eq_norm,←(U n t).map_sub]
      exact cutoffEvolution_isometric R hR p _ t (cutoffMesh_pos n) _
    have h₂ := dist_triangle (V t Y) (U n t Y) (U n t (y n))
    change dist ((-Complex.I) • V t Y) ((-Complex.I) • U n t (y n))<ε
    rw [dist_eq_norm,←smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul,←dist_eq_norm]
    rw [h₁,dist_comm Y] at h₂
    linarith [hu t]
  refine hasDerivAt_of_tendstoUniformly hD ?_ (fun t => hV t (R x)) t₀
  filter_upwards with n t
  let ev : (H→L[ℂ]H) →L[ℝ] H :=
    ((ContinuousLinearMap.apply ℂ H) (R x)).restrictScalars ℝ
  have hc := ev.hasFDerivAt.comp_hasDerivAt t
    (cutoffEvolution_hasDerivAt R hR p (cutoffMesh n) t (cutoffMesh_pos n))
  change HasDerivAt (fun u => U n u (R x)) _ t at hc
  have he : ev (U n t * ((-Complex.I) • regularFrequencyOp R p (cutoffMesh n)))=f' n t := by
    change (U n t) ((-Complex.I) • (regularFrequencyOp R p (cutoffMesh n) (R x))) =
      (-Complex.I) • U n t (y n)
    rw [map_smul]
    rfl
  rwa [he] at hc

#print axioms cutoff_uniform_on_each_state
#print axioms cutoff_generator_on_resolvent_range
end
end SAQG.Release.CentreUnitaryCutoff
