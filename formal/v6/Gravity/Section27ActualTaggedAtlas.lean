import Gravity.Section27ActualNativeAtlasInstance

/-! Keep the actual cap, flat, edge and circular-weld tags through
finite open subcover selection, so the corresponding local analytical
estimate can be used on precisely the same native restriction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Topology
namespace SAQG.Full.Gravity.ProductScreen
open LocalPoincare EdgeChart

def actualOriginalOpenData : ActualScalarChart→ActualNativeOpenData
  | .cap v => originalCapOpenData v
  | .flat s => originalFlatOpenData s
  | .edge k s => originalEdgeOpenData k s
  | .weld v => originalWeldOpenData v

def ActualIsOriginalBox {p : FourCoreScreen} (W : ActualNativeBoxAt p) : Prop :=
  W.native=actualOriginalOpenData W.native.chart

private theorem actual_open_native_has_box_retained
    (C : ActualNativeOpenData) {p : FourCoreScreen} (hp : p∈C.region) :
    ∃ W : ActualNativeBoxAt p,W.native=C := by
  let z := C.coord p
  have zD : z∈actualScalarChartDomain C.chart := C.coordDomain hp
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp (actual_scalar_chart_domain_open C.chart) z zD
  let r := ε/4
  have hr : 0<r := by dsimp [r]; positivity
  refine ⟨⟨C,hp,r,hr,?_⟩,rfl⟩
  rintro w ⟨h₁,h₂⟩
  apply hBall
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  have h₁' : abs (w.1-z.1)≤3*r := abs_le.mpr
    ⟨by linarith only [h₁.1],by linarith only [h₁.2]⟩
  have h₂' : abs (w.2-z.2)≤3*r := abs_le.mpr
    ⟨by linarith only [h₂.1],by linarith only [h₂.2]⟩
  have hR : 3*r<ε := by dsimp [r]; linarith only [hε]
  exact ⟨h₁'.trans_lt hR,h₂'.trans_lt hR⟩

theorem actual_four_core_tagged_native_box (p : FourCoreScreen) :
    ∃ W : ActualNativeBoxAt p,ActualIsOriginalBox W := by
  have H (j : ActualScalarChart) (hp : p∈(actualOriginalOpenData j).region) :
      ∃ W : ActualNativeBoxAt p,ActualIsOriginalBox W := by
    obtain ⟨W,hw⟩ := actual_open_native_has_box_retained (actualOriginalOpenData j) hp
    refine ⟨W,?_⟩
    unfold ActualIsOriginalBox
    rw [hw]
    cases j <;> rfl
  rcases original_actual_four_core_point_geometric_classification p with hc|hf|he|hw
  · obtain ⟨v,hv⟩ := hc; exact H (.cap v) hv
  · obtain ⟨s,hs⟩ := hf; exact H (.flat s) hs
  · obtain ⟨k,s,_,hW,hE⟩ := he; exact H (.edge k s) ⟨hW,hE⟩
  · obtain ⟨v,_,hW⟩ := hw; exact H (.weld v) hW

theorem actual_four_core_finite_tagged_covector_atlas :
    ∃ J : Finset FourCoreScreen,J.Nonempty ∧
      ∃ W : ∀ p : J,ActualNativeBoxAt p.val,
        (∀ i,ActualIsOriginalBox (W i)) ∧
        (∀ p,∃ i : J,p∈(W i).testRegion) ∧
        ∀ p,∃ i : J,p∈(W i).tracePatch.region := by
  classical
  let _ := CoverPoincare.actual_four_core_screen_compact
  let _ := CoverPoincare.actual_four_core_screen_connected
  let B := fun p=>Classical.choose (actual_four_core_tagged_native_box p)
  obtain ⟨J,hJn,hJ⟩ := CoverPoincare.actual_compact_finite_point_neighborhood_refinement
    (fun p=>(B p).testRegion) (fun p=>(actual_native_box_test_contains (B p)).1)
    (fun p=>(actual_native_box_test_contains (B p)).2)
  refine ⟨J,hJn,fun p=>B p.val,fun i=>Classical.choose_spec (actual_four_core_tagged_native_box i.val),hJ,?_⟩
  intro p
  obtain ⟨i,hi⟩ := hJ p
  have h := actual_native_box_nested (B i.val)
  exact ⟨i,h.2 (h.1 hi)⟩

#print axioms actual_four_core_tagged_native_box
#print axioms actual_four_core_finite_tagged_covector_atlas
end SAQG.Full.Gravity.ProductScreen
end
