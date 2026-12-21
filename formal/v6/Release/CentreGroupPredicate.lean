import Release.CentreGraphEvolution

namespace SAQG.Release.CentreUnitaryCutoff
open Filter
open scoped Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000

def HasFixedMomentumGroup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : H→L[ℂ]H) (p : ℝ) : Prop :=
  ∃ V : ℝ→H ≃ₗᵢ[ℂ] H,
    (∀ t x, Tendsto (fun n => cutoffEvolution R p (cutoffMesh n) t x) atTop (𝓝 (V t x))) ∧
    (∀ x, V 0 x=x) ∧ (∀ t s x, V (t+s) x=V t (V s x)) ∧
    (∀ x, Continuous (fun t => V t x))

theorem graph_has_fixed_momentum_group {D H K : Type*}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (J : D→L[ℂ]H) (M : D→L[ℂ]K) (hj : DenseRange J)
    (he : ∀ d e, inner ℂ d e=inner ℂ (J d) (J e)+inner ℂ (M d) (M e)) (p : ℝ) :
    HasFixedMomentumGroup (SAQG.Release.ShiftedMassSelfAdjoint.graphResolvent J) p :=
  SAQG.Release.ShiftedMassSelfAdjoint.graph_fixed_momentum_strong J M hj he p

#print axioms graph_has_fixed_momentum_group
end
end SAQG.Release.CentreUnitaryCutoff
