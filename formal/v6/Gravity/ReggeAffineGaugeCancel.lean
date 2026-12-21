import Gravity.ReggeVertexDisplacement
import Gravity.PhysicalDevelopedCircuit

/-! Pure displacement strain is a genuine gauge in an arbitrary
registered finite physical star. The full displacement Jacobian matches
the shared tangent. Its antisymmetric normal-plane part changes the
cell tetrad by an actual boost, and the closed product cancels. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 800000

structure NormalJacobian where
  tt : ℝ
  tm : ℝ
  mt : ℝ
  mm : ℝ

def NormalJacobian.apply (D : NormalJacobian) (v : NVec ℝ) : NVec ℝ :=
  ⟨D.tt*v.time+D.tm*v.axis,D.mt*v.time+D.mm*v.axis⟩

def NormalJacobian.metric (D : NormalJacobian) : MetricJet ℝ :=
  ⟨-2*D.tt,D.mt-D.tm,2*D.mm⟩

def NormalJacobian.gauge (D : NormalJacobian) : ℝ :=
  (D.tm+D.mt)/2

theorem NormalJacobian.fullFrame_eq (D : NormalJacobian) (v : NVec ℝ) :
    boostJet D.gauge (metricFrame (1/2) D.metric v)=⟨v,D.apply v⟩ := by
  simp only [NormalJacobian.metric,NormalJacobian.gauge,NormalJacobian.apply,
    boostJet,metricFrame,raiseMetric,addNV,mulNV]
  congr 2 <;> ring

def PhysicalNormalPlane.jacobian2 (P : PhysicalNormalPlane) (D : Coord →L[ℝ] Coord) : NormalJacobian :=
  ⟨(P.coordinate (D P.n)).time,(P.coordinate (D P.m)).time,
   (P.coordinate (D P.n)).axis,(P.coordinate (D P.m)).axis⟩

theorem PhysicalNormalPlane.jacobian2_apply (P : PhysicalNormalPlane)
    (D : Coord →L[ℝ] Coord) (v : NVec ℝ) :
    (P.jacobian2 D).apply v=P.coordinate (D (P.physical v)) := by
  simp only [PhysicalNormalPlane.jacobian2,NormalJacobian.apply,PhysicalNormalPlane.coordinate,
    PhysicalNormalPlane.physical,map_add,map_smul,smul_eq_mul]
  congr 1 <;> ring

theorem PhysicalNormalPlane.jacobian2_metric (P : PhysicalNormalPlane) (S : AffineCell)
    (h : 0<S.h) (p : Coord → EdgeMetric Coord) (ξ : Coord → Coord) (hξ : VertexEdgeStrain S p ξ) :
    (P.jacobian2 (S.vertexJacobian ξ)).metric=P.metric S p := by
  simp only [PhysicalNormalPlane.jacobian2,NormalJacobian.metric,PhysicalNormalPlane.metric,
    PhysicalNormalPlane.coordinate,interp_of_vertex_strain S h p ξ hξ,displacementStrain_apply]
  rw [flatPair_comm (S.vertexJacobian ξ P.n) P.n,flatPair_comm (S.vertexJacobian ξ P.n) P.m,
    flatPair_comm (S.vertexJacobian ξ P.m) P.m]
  congr 1 <;> ring

theorem PhysicalNormalPlane.vertexStrain_gaugedFrame (P : PhysicalNormalPlane) (S : AffineCell)
    (h : 0<S.h) (p : Coord → EdgeMetric Coord) (ξ : Coord → Coord) (hξ : VertexEdgeStrain S p ξ)
    (v : NVec ℝ) :
    boostJet (P.jacobian2 (S.vertexJacobian ξ)).gauge (metricFrame (1/2) (P.metric S p) v)=
      ⟨v,P.coordinate (S.vertexJacobian ξ (P.physical v))⟩ := by
  rw [←P.jacobian2_metric S h p ξ hξ,NormalJacobian.fullFrame_eq,P.jacobian2_apply]

def PlaneIncidence.vertexGauge {P : PhysicalNormalPlane} (_ : PlaneIncidence P)
    (ξ : Coord → Coord) (S : AffineCell) : ℝ :=
  (P.jacobian2 (S.vertexJacobian ξ)).gauge

theorem PlaneIncidence.before_size {P : PhysicalNormalPlane} (X : PlaneIncidence P) : 0<X.before.h := by
  unfold PlaneIncidence.before
  cases X.side with
  | left => exact X.A.positive_cell_scales.2
  | right => exact X.A.positive_cell_scales.1

theorem PlaneIncidence.after_size {P : PhysicalNormalPlane} (X : PlaneIncidence P) : 0<X.after.h := by
  unfold PlaneIncidence.after
  cases X.side with
  | left => exact X.A.positive_cell_scales.1
  | right => exact X.A.positive_cell_scales.2

theorem PlaneIncidence.vertexJacobian_axis_match {P : PhysicalNormalPlane} (X : PlaneIncidence P)
    (ξ : Coord → Coord) : X.before.vertexJacobian ξ X.axis=X.after.vertexJacobian ξ X.axis := by
  obtain ⟨u,hu⟩ := X.axis_tangent
  rw [←hu]
  have H := X.A.vertexJacobian_same_trace ξ u
  unfold PlaneIncidence.before PlaneIncidence.after
  cases X.side with
  | left => exact H.symm
  | right => exact H

theorem PlaneIncidence.vertexStrain_gauged_transition_zero {P : PhysicalNormalPlane} (X : PlaneIncidence P)
    (p : Coord → EdgeMetric Coord) (ξ : Coord → Coord)
    (hb : VertexEdgeStrain X.before p ξ) (ha : VertexEdgeStrain X.after p ξ) :
    X.transition p+X.vertexGauge ξ X.after-X.vertexGauge ξ X.before=0 := by
  let v := metricFrame (1/2) (P.metric X.before p) X.ray
  let w := metricFrame (1/2) (P.metric X.after p) X.ray
  let b := X.transition p
  let g₀ := X.vertexGauge ξ X.before
  let g₁ := X.vertexGauge ξ X.after
  have hm : boostJet b v=w := X.transition_matches p
  have hv : boostJet g₀ v=⟨X.ray,P.coordinate (X.before.vertexJacobian ξ X.axis)⟩ := by
    unfold g₀ v PlaneIncidence.vertexGauge
    rw [P.vertexStrain_gaugedFrame X.before X.before_size p ξ hb,X.axis_coordinates]
  have hw : boostJet g₁ w=⟨X.ray,P.coordinate (X.after.vertexJacobian ξ X.axis)⟩ := by
    unfold g₁ w PlaneIncidence.vertexGauge
    rw [P.vertexStrain_gaugedFrame X.after X.after_size p ξ ha,X.axis_coordinates]
  have ht := gauged_transition v w b g₀ g₁ hm
  rw [hw,←X.vertexJacobian_axis_match ξ,←hv] at ht
  have h' : boostJet (b+g₁-g₀) (boostJet g₀ v)=boostJet 0 (boostJet g₀ v) := by
    rw [ht,boostJet_zero]
  exact boost_parameter_unique (boostJet g₀ v) X.ray_future_axis.ne' _ _ h'

theorem developedAlong_all_zero {E : Type} (b : E → ℝ) (v : NJet ℝ) (es : List E)
    (h : ∀ e∈es,b e=0) : developedAlong b v es=v := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih =>
    rw [developedAlong,h e (by simp),boostJet_zero]
    exact ih _ (fun e he => h e (by simp [he]))

theorem PhysicalDevelopedRegistry.defect_zero_of_vertex_strain {T H : Type}
    (D : PhysicalDevelopedRegistry T H) (p : Coord → EdgeMetric Coord)
    (ξ : Coord → Coord) (hs : ∀ S, VertexEdgeStrain S p ξ) (h : H) : D.defect p h=0 := by
  let P := physicalAnchor D.A (D.ref h)
  let g := fun S : AffineCell => (P.jacobian2 (S.vertexJacobian ξ)).gauge
  let G := fun e : T×TriangleLabel =>
    (D.incidence e).transition p+g (D.incidence e).after-g (D.incidence e).before
  have hG (e : T×TriangleLabel) (he : e∈D.walk h) : G e=0 := by
    have HH := (D.covers h e).mp he
    have hp : physicalAnchor D.A (D.ref (D.hinge e))=P :=
      congrArg (fun z => physicalAnchor D.A (D.ref z)) HH
    have hg (S : AffineCell) : (D.incidence e).vertexGauge ξ S=g S := by
      unfold PlaneIncidence.vertexGauge g
      rw [hp]
    have hZero := (D.incidence e).vertexStrain_gauged_transition_zero p ξ (hs _) (hs _)
    simpa only [hg,G] using hZero
  have hEq := D.holonomy_gauge p g h
  change developedAlong G ⟨⟨1,0⟩,⟨0,0⟩⟩ (D.walk h)=D.holonomy p h at hEq
  rw [developedAlong_all_zero G _ _ hG] at hEq
  unfold PhysicalDevelopedRegistry.defect
  rw [←hEq]
  norm_num

/-- At an arbitrary anchor, both the constant perturbation and its first
spatial Taylor term contribute no linearized signed defect on the actual
finite registered star. This is vertex/gauge cancellation, not a
linearity, symmetry or admissibility axiom about the defect function. -/
theorem PhysicalDevelopedRegistry.defect_annihilates_actual_affine {T H : Type}
    (D : PhysicalDevelopedRegistry T H) (K : EdgeMetric Coord)
    (B : FlatDevelopedJet.LinearStrain) (c : Coord)
    (hB : ∀ x u v,B x u v=B x v u) (h : H) :
    D.defect (actualAffineStrain K B c) h=0 :=
  D.defect_zero_of_vertex_strain _ (actualAffineVertexMove K B c)
    (fun S => actual_affine_is_vertex_strain S K B c hB) h

end
end SAQG.Sections.Gravity.ReggeInterpolation
