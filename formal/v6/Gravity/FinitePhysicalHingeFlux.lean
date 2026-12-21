import Gravity.AdjacentFacetAllHinges
import Gravity.ReggeFacetJump

/-! All proper physical triangle fluxes of actual adjacent cell pairs
regrouped into a finite hinge registry. Each incidence uses the signed
normal-plane crossing convention on the actual outward conormal.
Identifying this computed crossing sum with an independently registered
developed holonomy is explicitly a different statement. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes SAQG.Gravity
open scoped BigOperators ContDiff
noncomputable section

abbrev TriangleLabel := Option (Fin 3)

def SpacelikeAffineFacet.triangleConormal (F : SpacelikeAffineFacet) : TriangleLabel → Coord
  | none => F.capOutward 0
  | some k => F.outwardLower k

def SpacelikeAffineFacet.triangleMeasure (F : SpacelikeAffineFacet) : TriangleLabel → Measure Coord
  | none => F.capProperMeasure 0
  | some k => F.lowerAreaMeasure k

def adaptedTriangleAxis (s : Side) (m : Coord) : Coord :=
  match s with | .left => m | .right => -m

def AdjacentSpacelikeFacet.incidenceJet (A : AdjacentSpacelikeFacet) (p : Coord → EdgeMetric Coord)
    (s : Side) (i : TriangleLabel) (S : AffineCell) : MetricJet ℝ :=
  let m := adaptedTriangleAxis s (A.facet.triangleConormal i)
  ⟨interpBilinear S p A.normal A.normal,interpBilinear S p A.normal m,interpBilinear S p m m⟩

theorem AdjacentSpacelikeFacet.signed_triangle_crossing (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) (s : Side) (i : TriangleLabel) :
    2*(-crossingGluing (1/2) s (A.incidenceJet p s i A.future) (A.incidenceJet p s i A.past)) =
      A.jumpForm p (A.facet.triangleConormal i) := by
  cases s <;>
    simp [crossingGluing,gluingRapidity,AdjacentSpacelikeFacet.incidenceJet,
      AdjacentSpacelikeFacet.jumpForm,adaptedTriangleAxis,LinearMap.sub_apply,map_neg] <;> ring

def AdjacentSpacelikeFacet.testedTriangleFlux (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) (φ : Coord → ℝ) (i : TriangleLabel) : ℝ :=
  ∫ x, A.jumpForm p (A.facet.triangleConormal i)*φ x ∂A.facet.triangleMeasure i

theorem AdjacentSpacelikeFacet.testedTriangleFlux_crossing (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) (φ : Coord → ℝ) (s : Side) (i : TriangleLabel) :
    A.testedTriangleFlux p φ i =
      2*(-crossingGluing (1/2) s (A.incidenceJet p s i A.future) (A.incidenceJet p s i A.past))*
        (∫ x, φ x ∂A.facet.triangleMeasure i) := by
  rw [AdjacentSpacelikeFacet.testedTriangleFlux,integral_const_mul,A.signed_triangle_crossing]

theorem AdjacentSpacelikeFacet.jump_flux_sum (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) (φ : Coord → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (∫ x, derivativeIn (A.facet.tangent (A.raised p)) φ x ∂A.facet.properMeasure) =
      ∑ i : TriangleLabel, A.testedTriangleFlux p φ i := by
  rw [Fintype.sum_option]
  exact A.all_triangle_jump_flux p φ hφ

theorem finite_physical_hinge_regroup {T H : Type} [Fintype T] [Fintype H] [DecidableEq H]
    (A : T → AdjacentSpacelikeFacet) (hinge : T → TriangleLabel → H)
    (side : T → TriangleLabel → Side) (p : Coord → EdgeMetric Coord)
    (φ : Coord → ℝ) (hφ : ContDiff ℝ 1 φ)
    (measure : H → Measure Coord)
    (trueArea : ∀ t i, (A t).facet.triangleMeasure i=measure (hinge t i)) :
    (∑ t : T, ∫ x, derivativeIn ((A t).facet.tangent ((A t).raised p)) φ x ∂(A t).facet.properMeasure) =
      ∑ h : H, 2*(-(∑ t : T, ∑ i : TriangleLabel,
        if hinge t i=h then crossingGluing (1/2) (side t i)
          ((A t).incidenceJet p (side t i) i (A t).future)
          ((A t).incidenceJet p (side t i) i (A t).past) else 0)) *
        (∫ x, φ x ∂measure h) := by
  classical
  let angle := fun t i => crossingGluing (1/2) (side t i)
    ((A t).incidenceJet p (side t i) i (A t).future)
    ((A t).incidenceJet p (side t i) i (A t).past)
  let area := fun h => ∫ x, φ x ∂measure h
  have hflux (t : T) (i : TriangleLabel) :
      (A t).testedTriangleFlux p φ i=2*(-angle t i)*area (hinge t i) := by
    rw [(A t).testedTriangleFlux_crossing p φ (side t i) i,trueArea]
  simp_rw [(A _).jump_flux_sum p φ hφ,hflux]
  change (∑ t : T, ∑ i : TriangleLabel, 2*(-angle t i)*area (hinge t i)) =
     ∑ h : H, 2*(-(∑ t : T, ∑ i : TriangleLabel, if hinge t i=h then angle t i else 0))*area h
  have hc (t : T) (i : TriangleLabel) :
      2*(-angle t i)*area (hinge t i)=
        ∑ h : H, (if hinge t i=h then 2*(-angle t i)*area h else 0) := by
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [hc]
  have hswap :
      (∑ t : T, ∑ i : TriangleLabel, ∑ h : H, if hinge t i=h then 2*(-angle t i)*area h else 0) =
        ∑ h : H, ∑ t : T, ∑ i : TriangleLabel, if hinge t i=h then 2*(-angle t i)*area h else 0 := by
    trans ∑ t : T, ∑ h : H, ∑ i : TriangleLabel, if hinge t i=h then 2*(-angle t i)*area h else 0
    · apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro h _
  simp_rw [← Finset.sum_neg_distrib,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

end
end SAQG.Sections.Gravity.ReggeInterpolation
