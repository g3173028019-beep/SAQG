import Gravity.GeodesicEdge
import Gravity.ReggeInterpolation

/-! Changing chart does not change the length energy on the same
physical path. This requires the ordinary metric pullback and chain
rule for actual velocities; it does not independently assert that a
re-solved BVP belongs to the same unique chart branch. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter
open scoped Topology ContDiff Interval
noncomputable section

def chartPullbackEdgeMetric {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X→L[ℝ] Y) (g : EdgeMetric Y) :
    EdgeMetric X :=
  (((ContinuousLinearMap.compL ℝ X Y ℝ).flip L).comp g).comp L

theorem chartPullbackEdgeMetric_apply {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X→L[ℝ] Y) (g : EdgeMetric Y) (u v : X) :
    chartPullbackEdgeMetric L g u v=g (L u) (L v) := rfl

theorem actual_path_velocity_chart {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Ψ : X→Y) (γ vel : ℝ→X)
    (t : ℝ) (hg : HasDerivAt γ (vel t) t) (hΨ : DifferentiableAt ℝ Ψ (γ t)) :
    HasDerivAt (Ψ ∘ γ) ((fderiv ℝ Ψ (γ t)) (vel t)) t :=
  hΨ.hasFDerivAt.comp_hasDerivAt t hg

theorem actual_path_edgeEnergy_chart_eq {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Ψ : X→Y) (g : X→EdgeMetric X)
    (g' : Y→EdgeMetric Y) (γ vel : ℝ→X)
    (sameMetric : ∀ t∈uIcc (0:ℝ) 1,
      g (γ t)=chartPullbackEdgeMetric (fderiv ℝ Ψ (γ t)) (g' (Ψ (γ t)))) :
    edgeEnergy g' (Ψ ∘ γ) (fun t => (fderiv ℝ Ψ (γ t)) (vel t))=edgeEnergy g γ vel := by
  unfold edgeEnergy
  apply intervalIntegral.integral_congr
  intro t ht
  change _=g (γ t) (vel t) (vel t)
  rw [sameMetric t ht,chartPullbackEdgeMetric_apply] <;> rfl

theorem actual_path_edgeEnergy_chart_eq_of_computed_velocities {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ψ : X→Y) (g : X→EdgeMetric X) (g' : Y→EdgeMetric Y) (γ : ℝ→X)
    (hγ : ∀ t∈uIcc (0:ℝ) 1,DifferentiableAt ℝ γ t)
    (hΨ : ∀ t∈uIcc (0:ℝ) 1,DifferentiableAt ℝ Ψ (γ t))
    (sameMetric : ∀ t∈uIcc (0:ℝ) 1,
      g (γ t)=chartPullbackEdgeMetric (fderiv ℝ Ψ (γ t)) (g' (Ψ (γ t)))) :
    edgeEnergy g' (Ψ ∘ γ) (deriv (Ψ ∘ γ))=edgeEnergy g γ (deriv γ) := by
  rw [←actual_path_edgeEnergy_chart_eq Ψ g g' γ (deriv γ) sameMetric]
  unfold edgeEnergy
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [(actual_path_velocity_chart Ψ γ (deriv γ) t (hγ t ht).hasDerivAt (hΨ t ht)).deriv]

end
end SAQG.Sections.Gravity.ReggeInterpolation
