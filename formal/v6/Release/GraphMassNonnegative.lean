import Release.ClosedMassFormRepresentation

namespace SAQG.Release.ShiftedMassSelfAdjoint
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 850000

variable {D H K : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem representedMass_nonnegative (J : D→L[ℂ]H) (M : D→L[ℂ]K)
    (hJ : DenseRange J)
    (hGraph : ∀ d e, inner ℂ d e=inner ℂ (J d) (J e)+inner ℂ (M d) (M e))
    (x : (representedMass J hJ).domain) :
    0≤(inner ℂ (representedMass J hJ x) (x:H)).re := by
  obtain ⟨u,rfl⟩ := (graphResolventEquiv J hJ).surjective x
  have he := representedMass_form_identity J M hJ hGraph u (J.adjoint u)
  change 0 ≤ (inner ℂ (representedMass J hJ (graphResolventEquiv J hJ u)) (J (J.adjoint u))).re
  rw [he]
  change 0 ≤ RCLike.re (inner ℂ (M (J.adjoint u)) (M (J.adjoint u)))
  rw [←norm_sq_eq_re_inner (𝕜:=ℂ)]
  positivity

#print axioms representedMass_nonnegative
end
end SAQG.Release.ShiftedMassSelfAdjoint
