import Gravity.FinitePhysicalHingeFlux
import Gravity.ProperFaceMeasure

/-! Test measures in the physical incidence sum are forced by matching the
actual three hinge vertices up to permutation. There is no independent
equality of registered area measures left in this adapter. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set MeasureTheory AffineStar SAQG.Gravity
open scoped BigOperators ContDiff
noncomputable section

def SpacelikeAffineFacet.triangleProperParam (F : SpacelikeAffineFacet) :
    TriangleLabel → ProperParam 2
  | none => F.capProperParam 0
  | some k => F.lowerProperParam k

theorem SpacelikeAffineFacet.lowerProper_measure (F : SpacelikeAffineFacet) (k : Fin 3) :
    (F.lowerProperParam k).measure=F.lowerAreaMeasure k := by
  have h : (F.lowerProperParam k).embed=F.lowerTriangleParam k := funext (F.lowerProper_embed k)
  unfold ProperParam.measure SpacelikeAffineFacet.lowerAreaMeasure
  rw [F.lowerProper_density,h]

theorem SpacelikeAffineFacet.triangleMeasure_from_chart (F : SpacelikeAffineFacet)
    (i : TriangleLabel) :
    F.triangleMeasure i=(F.triangleProperParam i).measure := by
  rcases i with _|i
  · exact ((F.relabel (capSwap 0)).lowerProper_measure 0).symm
  · exact (F.lowerProper_measure i).symm

theorem finite_hinges_from_matching_physical_vertices {T H : Type}
    [Fintype T] [Fintype H] [DecidableEq H]
    (A : T → AdjacentSpacelikeFacet) (hinge : T → TriangleLabel → H)
    (side : T → TriangleLabel → Side) (registered : H → ProperParam 2)
    (p : Coord → EdgeMetric Coord) (φ : Coord → ℝ) (hφ : ContDiff ℝ 1 φ)
    (matchHinge : ∀ t i, ∃ σ : Equiv.Perm (Option (Fin 2)), ∀ j,
      ((A t).facet.triangleProperParam i).vertex j=(registered (hinge t i)).vertex (σ j)) :
    (∑ t : T, ∫ x, derivativeIn ((A t).facet.tangent ((A t).raised p)) φ x ∂(A t).facet.properMeasure) =
      ∑ h : H, 2*(-(∑ t : T, ∑ i : TriangleLabel,
        if hinge t i=h then crossingGluing (1/2) (side t i)
          ((A t).incidenceJet p (side t i) i (A t).future)
          ((A t).incidenceJet p (side t i) i (A t).past) else 0)) *
        (∫ x, φ x ∂(registered h).measure) := by
  apply finite_physical_hinge_regroup A hinge side p φ hφ (fun h => (registered h).measure)
  intro t i
  rw [(A t).facet.triangleMeasure_from_chart]
  obtain ⟨σ,hm⟩ := matchHinge t i
  exact (registered (hinge t i)).same_vertices_measure ((A t).facet.triangleProperParam i) σ hm

end
end SAQG.Sections.Gravity.ReggeInterpolation
