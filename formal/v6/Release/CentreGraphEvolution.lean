import Release.CentrePositiveResolvent
import Release.CentreTimeContinuity

/-! Strongly continuous centre evolution for a graph Hilbert
pair. This bundles all spectral properties before the concrete
three-channel graph is substituted. -/
namespace SAQG.Release.ShiftedMassSelfAdjoint
open Set Filter ContinuousLinearMap
open SAQG.Release.CentreUnitaryCutoff
open scoped Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000

variable {D H K : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem graph_fixed_momentum_strong (J : D→L[ℂ]H) (M : D→L[ℂ]K)
    (hj : DenseRange J)
    (hE : ∀ d e, inner ℂ d e=inner ℂ (J d) (J e)+inner ℂ (M d) (M e)) (p : ℝ) :
    let R := graphResolvent J
    ∃ V : ℝ→H ≃ₗᵢ[ℂ] H,
      (∀ t x, Tendsto (fun n => cutoffEvolution R p (cutoffMesh n) t x) atTop (𝓝 (V t x))) ∧
      (∀ x, V 0 x=x) ∧ (∀ t s x, V (t+s) x=V t (V s x)) ∧
      (∀ x, Continuous (fun t => V t x)) := by
  let R := graphResolvent J
  have hR : IsSelfAdjoint R :=
    ContinuousLinearMap.isSelfAdjoint_iff'.2 (graphResolvent_adjoint_eq J)
  have hs : spectrum ℝ R ⊆ Icc 0 1 := graphResolvent_real_spectrum J M hE
  have hd : DenseRange R := graphResolvent_denseRange J hj
  obtain ⟨V,hV,h₀,hG⟩ := cutoffEvolution_unitary_group_exists R hR hs hd p
  exact ⟨V,hV,h₀,hG,cutoff_unitary_limit_strong_continuous R hR hs hd p V hV⟩

#print axioms graph_fixed_momentum_strong
end
end SAQG.Release.ShiftedMassSelfAdjoint
