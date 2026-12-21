import Release.CentreCutoffStrongExistence

/-! The exact cutoff limit is complex-linear as well as isometric and
onto, so each parameter gives a genuine unitary map. -/
namespace SAQG.Release.CentreUnitaryCutoff
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 850000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cutoffEvolution_unitary_group_exists (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (hs : spectrum ℝ R ⊆ Set.Icc 0 1) (hD : DenseRange R) (p : ℝ) :
    ∃ V : ℝ→H ≃ₗᵢ[ℂ] H,
      (∀ t x, Tendsto (fun n => cutoffEvolution R p (cutoffMesh n) t x) atTop (𝓝 (V t x))) ∧
      (∀ x, V 0 x=x) ∧ (∀ t s x, V (t+s) x=V t (V s x)) := by
  obtain ⟨V,hV,hO,hG,hN,hB⟩ := cutoffEvolution_strong_group_exists R hR hs hD p
  let A (t : ℝ) : H →ₗᵢ[ℂ] H :=
    { toLinearMap :=
        { toFun := V t
          map_add' := fun x y => tendsto_nhds_unique
            (by simpa only [map_add] using (hV t (x+y))) ((hV t x).add (hV t y))
          map_smul' := fun c x => tendsto_nhds_unique
            (by simpa only [map_smul, RingHom.id_apply] using (hV t (c • x)))
            ((hV t x).const_smul c) }
      norm_map' := hN t }
  let U (t : ℝ) : H ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective (A t) (hB t).2
  exact ⟨U,hV,hO,hG⟩

#print axioms cutoffEvolution_unitary_group_exists
end
end SAQG.Release.CentreUnitaryCutoff
