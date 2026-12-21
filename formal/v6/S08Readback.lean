import S08Metric
import Atlas8Orientation

/-! All independently realized histories that agree on a physical
metric and connection give the same tested action at a common level.
The statement compares *original* level numbers, so histories with
different first valid mesh levels can be compared without padding. -/
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled GeodesicBVP RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 900

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
variable [fh : ∀ n,Fintype (H n)]

def actionFromRegisteredEdges (R : PhysicalFiniteRefinement Q T E H)
    (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) (n : ℕ) (L : Q n→EdgeData)
    (sign : ∀ h,Fin ((R.registry n).walk h).length→Bool) : ℝ :=
  ∑ h : H n,
    let D := R.registry n
    let X := D.indexedIncidence h
    let j := D.headIndex h
    let e := fun u v=>L (R.incidentCell n h j) ((X j).afterHingeVertex u) ((X j).afterHingeVertex v)
    let area := triangleArea ![e none (some 0),e none (some 1),e (some 0) (some 1)]
    let P := physicalAnchor D.A (D.ref h)
    let defect := ∑ i : Fin (D.walk h).length,P.actualEdgeWedge (X i).after
      (L (R.incidentCell n h i)) (sign h i) (X i).ray (X (finRotate _ i)).ray
    2*φ (R.hingeSample z n h)*area*defect

/-- The relation is partial. It assigns no surrogate value when a coarse
edge cannot be read by a genuine short-branch chart. -/
def RegisteredActionRead (R : PhysicalFiniteRefinement Q T E H)
    (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) (n : ℕ)
    (g : Coord→EdgeMetric Coord) (Γ : Coord→Connection Coord) (a : ℝ) : Prop :=
  ∃ (L : Q n→EdgeData) (sign : ∀ h,Fin ((R.registry n).walk h).length→Bool),
    (∀ q i j,∃ (W : UniformChart ℝ Coord) (s : ℝ),
      W.origin s=(R.cell n q).S.vertex i ∧
      W.scale s • W.direction s=(R.cell n q).S.vertex j-(R.cell n q).S.vertex i ∧
      (∀ x,W.g (s,x)=g x) ∧ (∀ x,W.Γ (s,x)=Γ x) ∧ W.physicalEnergy s=L q i j) ∧
    (∀ h i,let X := (R.registry n).indexedIncidence h
      let d := SignedGramAngle.orientedArea (X i).ray (X (finRotate _ i)).ray
      if sign h i then 0<d else d<0) ∧
    actionFromRegisteredEdges R z φ n L sign=a

theorem RegisteredActionRead.unique {z : ∀ n,H n→Ref 2} {φ : Coord→ℝ} {n : ℕ}
    {g : Coord→EdgeMetric Coord} {Γ : Coord→Connection Coord} {a b : ℝ}
    (u : RegisteredActionRead R z φ n g Γ a) (v : RegisteredActionRead R z φ n g Γ b) :
    a=b := by
  obtain ⟨L,s,U,A,rfl⟩ := u
  obtain ⟨M,t,V,B,rfl⟩ := v
  have edge : L=M := by
    funext q i j
    obtain ⟨X,x,xx,xd,xg,xc,xl⟩ := U q i j
    obtain ⟨Y,y,yy,yd,yg,yc,yl⟩ := V q i j
    rw [←xl,←yl]
    exact X.same_edge_physical_energy Y x y (xx.trans yy.symm) (by rw [xx,yy,xd,yd])
      (fun p=>(xc p).trans (yc p).symm) (fun p=>(xg p).trans (yg p).symm)
  have orient : s=t := by
    funext h i
    have u := A h i
    have v := B h i
    cases e : s h i <;> cases f : t h i <;> simp only [e,f,Bool.false_eq_true,ite_false,ite_true] at u v ⊢
    all_goals exact False.elim (lt_asymm u v)
  rw [edge,orient]

theorem history_registered_action_read (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (k : ℕ) (G : PhysicalGeodesicHistory (R.actualTail k)) (n : ℕ) (t : ℝ) :
    RegisteredActionRead R z φ (n+k) (fun x=>G.g (t,x)) (fun x=>G.Γ (t,x))
      (G.sampledAction φ (fun m=>z (m+k)) n t) := by
  refine ⟨fun q=>G.squaredEdges n q t,G.pos n,?_,G.orientation_registered n,rfl⟩
  intro q i j
  exact ⟨G.edge n q i j,t,G.start n q i j t,G.direction n q i j t,
    fun x=>congrFun (G.metric n q i j) (t,x),fun x=>congrFun (G.connection n q i j) (t,x),rfl⟩

theorem native_common_level_action (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (k l : ℕ) (G : PhysicalGeodesicHistory (R.actualTail k)) (J : PhysicalGeodesicHistory (R.actualTail l))
    (n m : ℕ) (same : n+k=m+l) (t u : ℝ)
    (metric : ∀ x,G.g (t,x)=J.g (u,x)) (connection : ∀ x,G.Γ (t,x)=J.Γ (u,x)) :
    G.sampledAction φ (fun i=>z (i+k)) n t=J.sampledAction φ (fun i=>z (i+l)) m u := by
  have left := history_registered_action_read z φ k G n t
  rw [same,funext metric,funext connection] at left
  exact left.unique (history_registered_action_read z φ l J m u)

theorem native_common_tail_germ (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (k l : ℕ) (G : PhysicalGeodesicHistory (R.actualTail k)) (J : PhysicalGeodesicHistory (R.actualTail l))
    (agree : ∀ᶠ t in 𝓝 (0:ℝ),∀ x,G.g (t,x)=J.g (t,x) ∧ G.Γ (t,x)=J.Γ (t,x)) (n : ℕ) :
    G.sampledAction φ (fun i=>z (i+k)) (n+l) =ᶠ[𝓝 0]
      J.sampledAction φ (fun i=>z (i+l)) (n+k) := by
  filter_upwards [agree] with t ht
  exact native_common_level_action z φ k l G J (n+l) (n+k) (by omega) t t
    (fun x=>(ht x).1) (fun x=>(ht x).2)

#print axioms RegisteredActionRead.unique
#print axioms history_registered_action_read
#print axioms native_common_level_action
#print axioms native_common_tail_germ
end
end SAQG.Sections.Gravity.ReggeInterpolation
