import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Graph adjoint under an actual bounded invertible congruence. In
kinetic-normalized coordinates, this is the transformation needed for the
physical record shift; it is not similarity or assumed unitarity. -/
namespace SAQG.Release.MassGraphCongruence
open LinearPMap
open scoped InnerProductSpace LinearPMap
noncomputable section
set_option maxHeartbeats 800000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def transform (B : H ≃L[ℂ] H) (g : Submodule ℂ (H×H)) : Submodule ℂ (H×H) :=
  g.comap (LinearMap.prodMap B.toLinearEquiv.toLinearMap
    B.symm.toContinuousLinearMap.adjoint.toLinearMap)

theorem in_transform (B : H ≃L[ℂ] H) (g : Submodule ℂ (H×H)) (x y : H) :
    (x,y)∈transform B g ↔ (B x,B.symm.toContinuousLinearMap.adjoint y)∈g := Iff.rfl

private theorem adjoint_right_inverse (B : H ≃L[ℂ] H) (y : H) :
    B.symm.toContinuousLinearMap.adjoint (B.toContinuousLinearMap.adjoint y)=y := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (B (B.symm x)) y = inner ℂ x y
  rw [ContinuousLinearEquiv.apply_symm_apply]

private theorem adjoint_left_inverse (B : H ≃L[ℂ] H) (y : H) :
    B.toContinuousLinearMap.adjoint (B.symm.toContinuousLinearMap.adjoint y)=y := by
  simpa only [ContinuousLinearEquiv.symm_symm] using adjoint_right_inverse B.symm y

theorem transform_adjoint (B : H ≃L[ℂ] H) (g : Submodule ℂ (H×H)) :
    (transform B g).adjoint = transform B g.adjoint := by
  ext ⟨w,v⟩
  rw [Submodule.mem_adjoint_iff,in_transform,Submodule.mem_adjoint_iff]
  constructor
  · intro h x y hxy
    have Hr : (B.symm x,B.toContinuousLinearMap.adjoint y)∈transform B g := by
      rw [in_transform,ContinuousLinearEquiv.apply_symm_apply,adjoint_right_inverse]
      exact hxy
    specialize h _ _ Hr
    rw [ContinuousLinearMap.adjoint_inner_left] at h
    change inner ℂ y (B w)-inner ℂ (B.symm x) v=0 at h
    change inner ℂ y (B w)-inner ℂ x (B.symm.toContinuousLinearMap.adjoint v)=0
    rwa [ContinuousLinearMap.adjoint_inner_right]
  · intro h x y hxy
    rw [in_transform] at hxy
    specialize h _ _ hxy
    rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right] at h
    change inner ℂ y (B.symm (B w))-inner ℂ (B.symm (B x)) v=0 at h
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

theorem transform_self_adj_graph (B : H ≃L[ℂ] H) (g : Submodule ℂ (H×H))
    (hg : g.adjoint=g) : (transform B g).adjoint=transform B g := by
  rw [transform_adjoint,hg]

#print axioms transform_adjoint
#print axioms transform_self_adj_graph
end
end SAQG.Release.MassGraphCongruence
