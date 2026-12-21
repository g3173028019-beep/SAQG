import Release.ShiftedMassSelfAdjoint

/-! Riesz reconstruction of the self-adjoint operator of a closed form represented
on its graph Hilbert space. This is the abstract operator step, not yet the
concrete release-form Hilbert-space construction. -/
namespace SAQG.Release.ShiftedMassSelfAdjoint
open scoped InnerProductSpace LinearPMap
open ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 900000

variable {D H K : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def graphResolvent (J : D →L[ℂ] H) : H →L[ℂ] H :=
  J.comp J.adjoint

theorem graphResolvent_adjoint_eq (J : D →L[ℂ] H) :
    (graphResolvent J).adjoint = graphResolvent J := by
  simp [graphResolvent, ContinuousLinearMap.adjoint_comp]

theorem graphResolvent_injective (J : D →L[ℂ] H) (hJ : DenseRange J) :
    Function.Injective (graphResolvent J) := by
  have htop : J.range.topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.1 hJ
  have hker : J.adjoint.ker = ⊥ := by
    rw [← J.orthogonal_range, ← Submodule.orthogonal_closure, htop, Submodule.top_orthogonal_eq_bot]
  apply (LinearMap.ker_eq_bot (f:= (graphResolvent J).toLinearMap)).1
  rw [show (graphResolvent J).toLinearMap.ker = J.adjoint.ker from
    J.ker_self_comp_adjoint, hker]

theorem graphResolvent_denseRange (J : D →L[ℂ] H) (hJ : DenseRange J) :
    DenseRange (graphResolvent J) := by
  show Dense (↑(graphResolvent J).range : Set H)
  apply Submodule.dense_iff_topologicalClosure_eq_top.2
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ContinuousLinearMap.orthogonal_range,
    graphResolvent_adjoint_eq,
    show (graphResolvent J).ker = ⊥ from LinearMap.ker_eq_bot.2 (graphResolvent_injective J hJ),
    Submodule.bot_orthogonal_eq_top]

def graphResolventEquiv (J : D →L[ℂ] H) (hJ : DenseRange J) :
    H ≃ₗ[ℂ] (graphResolvent J).range :=
  LinearEquiv.ofInjective (graphResolvent J).toLinearMap (graphResolvent_injective J hJ)

def representedMass (J : D →L[ℂ] H) (hJ : DenseRange J) : H →ₗ.[ℂ] H where
  domain := (graphResolvent J).range
  toFun := (graphResolventEquiv J hJ).symm.toLinearMap - (graphResolvent J).range.subtype

theorem representedMass_apply (J : D →L[ℂ] H) (hJ : DenseRange J) (u : H) :
    representedMass J hJ (graphResolventEquiv J hJ u) = u-graphResolvent J u := by
  change (graphResolventEquiv J hJ).symm (graphResolventEquiv J hJ u) -
    graphResolvent J u = _
  rw [LinearEquiv.symm_apply_apply]

theorem representedMass_selfAdjoint (J : D →L[ℂ] H) (hJ : DenseRange J) :
    IsSelfAdjoint (representedMass J hJ) := by
  refine selfAdjoint_of_shift_onto _ (graphResolvent_denseRange J hJ) ?_ ?_
  · intro x y
    obtain ⟨u,rfl⟩ := (graphResolventEquiv J hJ).surjective x
    obtain ⟨v,rfl⟩ := (graphResolventEquiv J hJ).surjective y
    rw [representedMass_apply,representedMass_apply]
    change inner ℂ (u-graphResolvent J u) (graphResolvent J v) =
      inner ℂ (graphResolvent J u) (v-graphResolvent J v)
    rw [inner_sub_left,inner_sub_right,← (graphResolvent J).adjoint_inner_right u v,
      graphResolvent_adjoint_eq]
  · intro u
    refine ⟨graphResolventEquiv J hJ u,?_⟩
    rw [representedMass_apply]
    exact sub_add_cancel _ _

theorem representedMass_form_identity (J : D →L[ℂ] H) (M : D →L[ℂ] K)
    (hJ : DenseRange J)
    (hGraph : ∀ d e, inner ℂ d e=inner ℂ (J d) (J e)+inner ℂ (M d) (M e))
    (u : H) (e : D) :
    inner ℂ (representedMass J hJ (graphResolventEquiv J hJ u)) (J e)
      = inner ℂ (M (J.adjoint u)) (M e) := by
  rw [representedMass_apply,inner_sub_left,←J.adjoint_inner_left,hGraph]
  change inner ℂ (J (J.adjoint u)) (J e)+_ - inner ℂ (J (J.adjoint u)) (J e) = _
  abel

#print axioms graphResolvent_injective
#print axioms graphResolvent_denseRange
#print axioms representedMass_selfAdjoint
#print axioms representedMass_form_identity
end
end SAQG.Release.ShiftedMassSelfAdjoint
