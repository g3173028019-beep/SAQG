import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Hilbert-space criterion for completing the closed mass form. The
surjectivity requirement is the resolvent coverage, not an assumption of
self-adjointness. Actual restricted form construction is separate. -/
namespace SAQG.Release.ShiftedMassSelfAdjoint
open LinearPMap
open scoped InnerProductSpace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Surjectivity of one real shifted symmetric operator rules out an adjoint
domain extension. This is appropriate to a nonnegative closed form where
the range proof should use the graph-Hilbert Riesz solve. -/
theorem selfAdjoint_of_shift_onto (A : H →ₗ.[ℂ] H)
    (hD : Dense (A.domain : Set H)) (hS : A.IsFormalAdjoint A)
    (hO : ∀ w : H, ∃ y : A.domain, A y+(y:H)=w) :
    IsSelfAdjoint A := by
  have hA : A ≤ A† := hS.le_adjoint hD
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm ?_ hA
  have hdom (x : A†.domain) : (x:H)∈ A.domain := by
    obtain ⟨y,hy⟩ := hO (A† x+(x:H))
    have hpair (v : A.domain) : inner ℂ ((x:H)-(y:H)) (A v+(v:H))=0 := by
      rw [inner_sub_left, inner_add_right, inner_add_right,
        ←A.adjoint_isFormalAdjoint hD x v, ←hS y v, ←inner_add_left, ←inner_add_left, hy, sub_self]
    obtain ⟨w,hw⟩ := hO ((x:H)-(y:H))
    have hz := hpair w
    rw [hw,inner_self_eq_zero,sub_eq_zero] at hz
    exact hz.symm ▸ y.property
  refine ⟨fun x hx => hdom ⟨x,hx⟩, ?_⟩
  intro x y hxy
  exact (hA.2 hxy.symm).symm

#print axioms selfAdjoint_of_shift_onto
end SAQG.Release.ShiftedMassSelfAdjoint
