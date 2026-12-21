import Gravity.SpacelikeFacetAllTriangles
import Gravity.ReggeFacetJump

/-! Gauge-free four-triangle flux on the shared physical tetrahedron of
two actual adjacent affine cells. The Regge jump covector is computed
from their edge integrals. Its metric dual in the proper Lorentz tangent
Gram and the unit conormals produce physical triangle fluxes, not chart
coordinate surrogate pairings. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes Matrix
open scoped BigOperators ContDiff
noncomputable section

structure AdjacentSpacelikeFacet where
  future : AffineCell
  past : AffineCell
  futureVertex : FacetLabel → Vtx
  pastVertex : FacetLabel → Vtx
  facet : SpacelikeAffineFacet
  future_geometry : ∀ i, facet.embed (simplexRefVertex i)=future.vertex (futureVertex i)
  past_geometry : ∀ i, facet.embed (simplexRefVertex i)=past.vertex (pastVertex i)
  normal : Coord
  normalUnit : lorentz normal normal= -1
  normalFuture : 0<d4 normal tilt
  normalFacet : ∀ w, lorentz normal (facet.tangent w)=0
  futureSide : ∃ v, lorentz normal (future.vertex v-facet.base)<0
  pastSide : ∃ v, 0<lorentz normal (past.vertex v-facet.base)

theorem AdjacentSpacelikeFacet.same_vertices (A : AdjacentSpacelikeFacet) (i : FacetLabel) :
    A.future.vertex (A.futureVertex i)=A.past.vertex (A.pastVertex i) :=
  (A.future_geometry i).symm.trans (A.past_geometry i)

theorem AdjacentSpacelikeFacet.tangent_is_true_span (A : AdjacentSpacelikeFacet) (v : Ref 3) :
    A.facet.tangent v=tangentialVector (A.future.vertex ∘ A.futureVertex) v := by
  have h0 : A.facet.base=A.future.vertex (A.futureVertex none) := by
    simpa [SpacelikeAffineFacet.embed,simplexRefVertex] using A.future_geometry none
  have h (i : Fin 3) : A.facet.tangent (refAxis i)=
      A.future.vertex (A.futureVertex (some i))-A.future.vertex (A.futureVertex none) := by
    rw [←A.future_geometry (some i),←h0]
    simp [SpacelikeAffineFacet.embed,simplexRefVertex]
  conv_lhs => rw [←refAxis_sum v]
  simp [map_sum,map_smul,h,tangentialVector]

theorem AdjacentSpacelikeFacet.tangential_jump_zero (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) (u v : Ref 3) :
    interpBilinear A.future p (A.facet.tangent u) (A.facet.tangent v)=
      interpBilinear A.past p (A.facet.tangent u) (A.facet.tangent v) := by
  simpa only [A.tangent_is_true_span] using shared_facet_tangential_match
    A.future A.past p A.futureVertex A.pastVertex A.same_vertices u v

def AdjacentSpacelikeFacet.jumpForm (A : AdjacentSpacelikeFacet) (p : Coord → EdgeMetric Coord) :
    Coord →ₗ[ℝ] ℝ :=
  interpBilinear A.future p A.normal-interpBilinear A.past p A.normal

def AdjacentSpacelikeFacet.mixed (A : AdjacentSpacelikeFacet) (p : Coord → EdgeMetric Coord) :
    Ref 3 := fun i => A.jumpForm p (A.facet.tangent (refAxis i))

def AdjacentSpacelikeFacet.raised (A : AdjacentSpacelikeFacet) (p : Coord → EdgeMetric Coord) :
    Ref 3 :=
  A.facet.gram.det⁻¹ • A.facet.gram.cramer (A.mixed p)

theorem AdjacentSpacelikeFacet.raised_pairing (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) (u : Ref 3) :
    lorentz (A.facet.tangent (A.raised p)) (A.facet.tangent u) = A.jumpForm p (A.facet.tangent u) := by
  have hs (x y : Coord) : lorentz x y=lorentz y x := by unfold lorentz d4; ring
  have hGram : A.facet.gram *ᵥ A.raised p=A.mixed p := by
    have hn : A.facet.gram.det≠0 := A.facet.gramDetPos.ne'
    unfold AdjacentSpacelikeFacet.raised
    rw [Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ hn,one_smul]
  rw [hs,A.facet.tangent_pair,hGram]
  conv_rhs => rw [←refAxis_sum u]
  simp [map_sum,map_smul,smul_eq_mul,AdjacentSpacelikeFacet.mixed]

theorem AdjacentSpacelikeFacet.lower_jump_flux (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) (k : Fin 3) :
    lorentz (A.facet.tangent (A.raised p)) (A.facet.outwardLower k)=A.jumpForm p (A.facet.outwardLower k) := by
  let u : Ref 3 :=
    (-(Real.sqrt (A.facet.gram.det*(A.facet.lowerGram k).det))⁻¹) • A.facet.cofactor k
  have h : A.facet.tangent u=A.facet.outwardLower k := by
    simp only [u,map_smul,SpacelikeAffineFacet.outwardLower]
  rw [←h]
  exact A.raised_pairing p u

theorem AdjacentSpacelikeFacet.cap_jump_flux (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) (k : Fin 3) :
    lorentz (A.facet.tangent (A.raised p)) (A.facet.capOutward k)=A.jumpForm p (A.facet.capOutward k) := by
  let F := A.facet.relabel (capSwap k)
  let u : Ref 3 := (-(Real.sqrt (F.gram.det*(F.lowerGram k).det))⁻¹) • F.cofactor k
  have h : A.facet.tangent (rebaseLinear (capSwap k) u)=A.facet.capOutward k := by
    change F.tangent u=F.outwardLower k
    simp only [u,map_smul,SpacelikeAffineFacet.outwardLower]
  rw [←h]
  exact A.raised_pairing p _

/-- Exact local regrouping on a physical shared tetrahedron: its actual
mixed Regge strain jump yields the tangential flux, and the four outgoing
physical triangle terms use that same jump evaluated on the unit outward
conormals. This compares no independently chosen developed holonomies. -/
theorem AdjacentSpacelikeFacet.all_triangle_jump_flux (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) (φ : Coord → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (∫ x, derivativeIn (A.facet.tangent (A.raised p)) φ x ∂A.facet.properMeasure) =
      (∫ x, A.jumpForm p (A.facet.capOutward 0)*φ x ∂A.facet.capProperMeasure 0)+
      ∑ k : Fin 3, ∫ x, A.jumpForm p (A.facet.outwardLower k)*φ x ∂A.facet.lowerAreaMeasure k := by
  rw [A.facet.all_triangles_stokes φ hφ (A.raised p)]
  simp_rw [A.cap_jump_flux,A.lower_jump_flux]

end
end SAQG.Sections.Gravity.ReggeInterpolation
