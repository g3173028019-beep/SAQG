import Release.ClosedMassFormRepresentation

/-! The graph pairing identifies the bounded operator in the cutoff
construction as the genuine unit-shift inverse of the mass. -/
namespace SAQG.Release.ShiftedMassSelfAdjoint
open scoped InnerProductSpace LinearPMap
noncomputable section
set_option maxHeartbeats 1200000
variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem representedMass_resolvent_pair_iff (J : D→L[ℂ]H) (hj : DenseRange J) (x y : H) :
    (x,y)∈(representedMass J hj).graph ↔ graphResolvent J (x+y)=x := by
  constructor
  · intro h
    rcases (LinearPMap.mem_graph_iff _).1 h with ⟨d,hd,hy⟩
    obtain ⟨u,rfl⟩ := (graphResolventEquiv J hj).surjective d
    change graphResolvent J u = x at hd
    rw [representedMass_apply,hd] at hy
    change u-x=y at hy
    have hu : x+y=u := by rw [←hy]; abel
    rw [hu,hd]
  · intro h
    apply (LinearPMap.mem_graph_iff _).2
    exact ⟨graphResolventEquiv J hj (x+y),h, by rw [representedMass_apply,h,add_sub_cancel_left]⟩

#print axioms representedMass_resolvent_pair_iff
end
end SAQG.Release.ShiftedMassSelfAdjoint
