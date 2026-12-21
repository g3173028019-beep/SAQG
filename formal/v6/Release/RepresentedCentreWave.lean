import Release.CentreStrongWaveCore
import Release.RepresentedMassResolventPair
import Release.CentreGroupPredicate

/-! The positive-frequency evolution acts on the very operator represented
by the closed mass graph. On Ran R² its strong second derivative solves
the fixed-momentum Klein–Gordon equation with this actual represented
mass; this does not assert spacetime-retarded support. -/
namespace SAQG.Release.ShiftedMassSelfAdjoint
open Filter Set ContinuousLinearMap SAQG.Release.CentreUnitaryCutoff
open scoped Topology InnerProductSpace LinearPMap
noncomputable section
set_option maxHeartbeats 1700000
variable {D H K : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem represented_mass_positive_frequency_wave_core (J : D→L[ℂ]H) (G : D→L[ℂ]K)
    (hj : DenseRange J)
    (he : ∀ d e, inner ℂ d e=inner ℂ (J d) (J e)+inner ℂ (G d) (G e))
    (p : ℝ) :
    let R := graphResolvent J
    ∃ V : ℝ→H ≃ₗᵢ[ℂ] H,
      (∀ t x, Tendsto (fun n => cutoffEvolution R p (cutoffMesh n) t x) atTop (𝓝 (V t x))) ∧
      (∀ x, V 0 x=x) ∧ (∀ t s x, V (t+s) x=V t (V s x)) ∧
      (∀ x, Continuous (fun t => V t x)) ∧
      ∀ x t, ∃ y : H, (R (R x),y)∈(representedMass J hj).graph ∧
        HasDerivAt (fun u => deriv (fun s => V s (R (R x))) u)
          (-(V t (((p:ℂ)^2) • R (R x) + y))) t := by
  intro R
  have hR : IsSelfAdjoint R :=
    ContinuousLinearMap.isSelfAdjoint_iff'.2 (graphResolvent_adjoint_eq J)
  have hr : spectrum ℝ R ⊆ Icc 0 1 := graphResolvent_real_spectrum J G he
  have hD : DenseRange R := graphResolvent_denseRange J hj
  obtain ⟨V,hV,h0,hG,hC⟩ := graph_fixed_momentum_strong J G hj he p
  refine ⟨V,hV,h0,hG,hC,?_⟩
  intro x t
  let y := R x-R (R x)
  have hy : R (R x)+y=R x := by unfold y; abel
  have hgraph : (R (R x),y) ∈ (representedMass J hj).graph := by
    apply (representedMass_resolvent_pair_iff J hj _ _).2
    change R (R (R x)+y)=R (R x)
    rw [hy]
  refine ⟨y,hgraph,?_⟩
  have hE : (p:ℂ)^2 • R (R x)+y =
      R x+((p:ℂ)^2-1) • R (R x) := by
    unfold y
    rw [sub_smul,one_smul]
    abel
  rw [hE]
  exact cutoff_second_derivative_on_resolvent_square R hR hr hD p V hV x t

#print axioms represented_mass_positive_frequency_wave_core
end
end SAQG.Release.ShiftedMassSelfAdjoint
