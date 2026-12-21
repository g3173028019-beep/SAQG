import Gravity.PhysicalDevelopedTransport

/-! The finite physical registry is joined to the **computed** developed
normal holonomy. Its cyclic cell walk and incidences are mesh topology,
not assumptions about holonomy. A reference plane is extracted from
actual incident tetrahedron/triangle data for each hinge. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes SAQG.Gravity
open scoped BigOperators ContDiff
noncomputable section

inductive PhysicalCellWalk {E : Type} (before after : E → AffineCell) :
    AffineCell → List E → AffineCell → Prop where
  | nil (c) : PhysicalCellWalk before after c [] c
  | cons (e) {tail c} : PhysicalCellWalk before after (after e) tail c →
      PhysicalCellWalk before after (before e) (e::tail) c

def developedAlong {E : Type} (b : E → ℝ) (v : NJet ℝ) : List E → NJet ℝ
  | [] => v
  | e::es => developedAlong b (boostJet (b e) v) es

theorem developedAlong_is_boost {E : Type} (b : E → ℝ) (v : NJet ℝ) (es : List E) :
    developedAlong b v es=boostJet ((es.map b).sum) v := by
  induction es generalizing v with
  | nil => exact (boostJet_zero v).symm
  | cons e es ih =>
    simp only [developedAlong,List.map_cons,List.sum_cons,ih,boost_jet_composes]
    rw [add_comm]

theorem developedAlong_gauge {E : Type} {before after : E → AffineCell}
    (g : AffineCell → ℝ) (b : E → ℝ) {es : List E} {c d : AffineCell}
    (path : PhysicalCellWalk before after c es d) (v : NJet ℝ) :
    developedAlong (fun x => b x+g (after x)-g (before x)) (boostJet (g c) v) es
      =boostJet (g d) (developedAlong b v es) := by
  induction path generalizing v with
  | nil => rfl
  | cons e _ ih =>
    simp only [developedAlong]
    rw [gauged_transition v (boostJet (b e) v) (b e) (g (before e)) (g (after e)) rfl,ih]

theorem developedAlong_gauge_closed {E : Type} {before after : E → AffineCell}
    (g : AffineCell → ℝ) (b : E → ℝ) {es : List E} {c : AffineCell}
    (path : PhysicalCellWalk before after c es c) (v : NJet ℝ) :
    developedAlong (fun x => b x+g (after x)-g (before x)) v es=developedAlong b v es := by
  have h := developedAlong_gauge g b path (boostJet (-g c) v)
  rw [boost_jet_composes,add_neg_cancel,boostJet_zero] at h
  rw [h,developedAlong_is_boost,developedAlong_is_boost,boost_jet_composes,boost_jet_composes]
  congr 1
  ring

def physicalAnchor {T : Type} (A : T → AdjacentSpacelikeFacet) (e : T×TriangleLabel) :
    PhysicalNormalPlane := PhysicalNormalPlane.ofIncidence (A e.1) e.2

def physicalIncidence {T H : Type} (A : T → AdjacentSpacelikeFacet)
    (hinge : T×TriangleLabel → H) (ref : H → T×TriangleLabel)
    (σ : T×TriangleLabel → Equiv.Perm (Option (Fin 2)))
    (hv : ∀ e j, ((A e.1).facet.triangleProperParam e.2).vertex j=
      (physicalAnchor A (ref (hinge e))).triangle.vertex (σ e j))
    (e : T×TriangleLabel) : PlaneIncidence (physicalAnchor A (ref (hinge e))) :=
  ⟨A e.1,e.2,σ e,hv e⟩

structure PhysicalDevelopedRegistry (T H : Type) where
  A : T → AdjacentSpacelikeFacet
  hinge : T×TriangleLabel → H
  ref : H → T×TriangleLabel
  ref_on_hinge : ∀ h, hinge (ref h)=h
  perm : T×TriangleLabel → Equiv.Perm (Option (Fin 2))
  physical_vertices : ∀ e j, ((A e.1).facet.triangleProperParam e.2).vertex j=
    (physicalAnchor A (ref (hinge e))).triangle.vertex (perm e j)
  walk : H → List (T×TriangleLabel)
  nodup : ∀ h, (walk h).Nodup
  covers : ∀ h e, e∈walk h ↔ hinge e=h
  start : H → AffineCell
  cells_close : ∀ h, PhysicalCellWalk
    (fun e => (physicalIncidence A hinge ref perm physical_vertices e).before)
    (fun e => (physicalIncidence A hinge ref perm physical_vertices e).after) (start h) (walk h) (start h)

def PhysicalDevelopedRegistry.incidence {T H : Type} (D : PhysicalDevelopedRegistry T H)
    (e : T×TriangleLabel) : PlaneIncidence (physicalAnchor D.A (D.ref (D.hinge e))) :=
  physicalIncidence D.A D.hinge D.ref D.perm D.physical_vertices e

def PhysicalDevelopedRegistry.holonomy {T H : Type} (D : PhysicalDevelopedRegistry T H)
    (p : Coord → EdgeMetric Coord) (h : H) : NJet ℝ :=
  developedAlong (fun e => (D.incidence e).transition p) ⟨⟨1,0⟩,⟨0,0⟩⟩ (D.walk h)

def PhysicalDevelopedRegistry.defect {T H : Type} (D : PhysicalDevelopedRegistry T H)
    (p : Coord → EdgeMetric Coord) (h : H) : ℝ := -(D.holonomy p h).dv.axis

theorem PhysicalDevelopedRegistry.holonomy_gauge {T H : Type}
    (D : PhysicalDevelopedRegistry T H) (p : Coord → EdgeMetric Coord)
    (g : AffineCell → ℝ) (h : H) :
    developedAlong (fun e => (D.incidence e).transition p+g (D.incidence e).after-
      g (D.incidence e).before) ⟨⟨1,0⟩,⟨0,0⟩⟩ (D.walk h)=D.holonomy p h :=
  developedAlong_gauge_closed _ _ (D.cells_close h) _

theorem PhysicalDevelopedRegistry.defect_sum {T H : Type}
    [Fintype T] [DecidableEq H] (D : PhysicalDevelopedRegistry T H)
    (p : Coord → EdgeMetric Coord) (h : H) :
    D.defect p h=-(∑ t : T, ∑ i : TriangleLabel, if D.hinge (t,i)=h then
      (D.incidence (t,i)).transition p else 0) := by
  classical
  unfold PhysicalDevelopedRegistry.defect PhysicalDevelopedRegistry.holonomy
  rw [developedAlong_is_boost]
  change -(0+(((D.walk h).map (fun e => (D.incidence e).transition p)).sum)*1)=_
  rw [zero_add,mul_one,←List.sum_toFinset _ (D.nodup h)]
  congr 1
  have he : (D.walk h).toFinset=Finset.univ.filter (fun e => D.hinge e=h) := by
    ext e
    simp [D.covers]
  rw [he,Finset.sum_filter,Fintype.sum_prod_type]

theorem exact_physical_facets_developed_defect {T H : Type}
    [Fintype T] [Fintype H] [DecidableEq H]
    (D : PhysicalDevelopedRegistry T H) (p : Coord → EdgeMetric Coord)
    (φ : Coord → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (∑ t : T, ∫ x, derivativeIn ((D.A t).facet.tangent ((D.A t).raised p))
          φ x ∂(D.A t).facet.properMeasure)=
      ∑ h : H, 2*D.defect p h*(∫ x, φ x ∂(physicalAnchor D.A (D.ref h)).triangle.measure) := by
  have h := finite_hinges_from_matching_physical_vertices D.A (fun t i => D.hinge (t,i))
    (fun t i => (D.incidence (t,i)).side)
    (fun h => (physicalAnchor D.A (D.ref h)).triangle) p φ hφ
    (fun t i => ⟨D.perm (t,i),D.physical_vertices (t,i)⟩)
  rw [h]
  simp_rw [D.defect_sum]
  have hr (t : T) (i : TriangleLabel) :
      (D.incidence (t,i)).transition p=
        crossingGluing (1/2) (D.incidence (t,i)).side
          ((D.A t).incidenceJet p (D.incidence (t,i)).side i (D.A t).future)
          ((D.A t).incidenceJet p (D.incidence (t,i)).side i (D.A t).past) :=
    (D.incidence (t,i)).transition_eq_registered p
  simp_rw [hr]

end
end SAQG.Sections.Gravity.ReggeInterpolation
