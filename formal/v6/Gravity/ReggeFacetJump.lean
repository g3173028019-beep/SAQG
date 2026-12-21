import Gravity.ReggeFacetTrace
import Gravity.FacetIntegral

/-! Physical common affine facets feed the actual signed LinearJump
calculation, with conormals in their true common tangent plane. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SAQG.Gravity MeasureTheory
noncomputable section

structure FacetPairGeometry where
  future : AffineCell
  past : AffineCell
  futureVertex : FacetLabel → Vtx
  pastVertex : FacetLabel → Vtx
  shared : ∀ i, future.vertex (futureVertex i)=past.vertex (pastVertex i)
  normal : Coord
  conormalCoefficients : Fin 3 → ℝ
  normalUnit : lorentz normal normal = -1
  normalFuture : 0<d4 normal tilt
  normalOrthogonal : ∀ u, lorentz normal (tangentialVector (future.vertex ∘ futureVertex) u)=0
  conormalUnit : lorentz (tangentialVector (future.vertex ∘ futureVertex) conormalCoefficients)
    (tangentialVector (future.vertex ∘ futureVertex) conormalCoefficients)=1
  conormalHinge₀ : lorentz (tangentialVector (future.vertex ∘ futureVertex) conormalCoefficients)
      (future.vertex (futureVertex (some 0))-future.vertex (futureVertex none))=0
  conormalHinge₁ : lorentz (tangentialVector (future.vertex ∘ futureVertex) conormalCoefficients)
      (future.vertex (futureVertex (some 1))-future.vertex (futureVertex none))=0
  conormalTowardHinge : lorentz (tangentialVector (future.vertex ∘ futureVertex) conormalCoefficients)
      (future.vertex (futureVertex (some 2))-future.vertex (futureVertex none))<0
  futureSide : ∃ v, lorentz normal (future.vertex v-future.vertex (futureVertex none))<0
  pastSide : ∃ v, 0<lorentz normal (past.vertex v-future.vertex (futureVertex none))

def FacetPairGeometry.conormal (G : FacetPairGeometry) : Coord :=
  tangentialVector (G.future.vertex ∘ G.futureVertex) G.conormalCoefficients

def FacetPairGeometry.jet (G : FacetPairGeometry) (p : Coord → EdgeMetric Coord)
    (S : AffineCell) : MetricJet ℝ :=
  ⟨interpBilinear S p G.normal G.normal,
    interpBilinear S p G.normal G.conormal,
    interpBilinear S p G.conormal G.conormal⟩

theorem FacetPairGeometry.jet_tangential (G : FacetPairGeometry) (p : Coord → EdgeMetric Coord) :
    (G.jet p G.future).p11=(G.jet p G.past).p11 :=
  shared_facet_tangential_match G.future G.past p G.futureVertex G.pastVertex G.shared
    G.conormalCoefficients G.conormalCoefficients

theorem FacetPairGeometry.signed_gluing (G : FacetPairGeometry) (p : Coord → EdgeMetric Coord) :
    boostJet (gluingRapidity (1/2) (G.jet p G.future) (G.jet p G.past))
      (metricFrame (1/2) (G.jet p G.past) ⟨0,1⟩) =
      metricFrame (1/2) (G.jet p G.future) ⟨0,1⟩ :=
  gluing_works _ _ _ (G.jet_tangential p).symm

theorem FacetPairGeometry.crossing_flux (G : FacetPairGeometry) (p : Coord → EdgeMetric Coord)
    (s : Side) :
    2*(-crossingGluing (1/2) s (G.jet p G.future) (G.jet p G.past)) =
      outwardReading s (interpBilinear G.future p G.normal G.conormal-
        interpBilinear G.past p G.normal G.conormal) := by
  rw [crossing_is_derived,crossing_sign _ (by norm_num : (2:ℝ)*(1/2)=1)]
  rfl

theorem FacetPairGeometry.local_collar_integration {X : Type} [MeasurableSpace X]
    (G : FacetPairGeometry) (p : Coord → EdgeMetric Coord) (s : Side) (c : CollarTest X) :
    c.curvaturePair (outwardReading s (interpBilinear G.future p G.normal G.conormal-
        interpBilinear G.past p G.normal G.conormal)) =
      2*(-crossingGluing (1/2) s (G.jet p G.future) (G.jet p G.past))*c.hingeIntegral := by
  rw [collar_boundary_realized,G.crossing_flux]

end
end SAQG.Sections.Gravity.ReggeInterpolation
