import Causal.ActualWardPhysicalAction

/-! A single phase function of the actual registered cut, with an
inherited *one-cut* anchor rather than unrelated constants on every
occurrence. The finite geometry has already proved the sign relation
for measured turns; this only chooses the opposite signs for one and
the same external angle reference on the two sides of a cut. -/
namespace SAQG.Causal.FacetTransport
noncomputable section
set_option maxHeartbeats 420000

structure ActualCutAnchorData where
  cut : ℝ→ShellEdge→ℝ
  outer : ℝ→ℝ→Bool→Fin 3→ℝ

def ActualCutAnchorData.step (A : ActualCutAnchorData) (x y : ℝ) : RegisteredOpenHinge→ℝ
  | .new e => A.cut y e
  | .old e => -A.cut x e
  | .side b k => A.outer x y b k

theorem ActualCutAnchorData.matches (A : ActualCutAnchorData) (x m y : ℝ) (e : ShellEdge) :
    A.step x m (.new e)+A.step m y (.old e)=0 := by
  simp [ActualCutAnchorData.step]

def ActualCutAnchorData.matrix (A : ActualCutAnchorData) (x y c : ℝ)
    (X : 1≤x) (W : x<y) (Y : y≤3) : EndpointQuadratic :=
  actualWardStepMatrix x y c X W Y (A.step x y)

def ActualCutAnchorData.cutPhase (A : ActualCutAnchorData) (p c : ℝ) (L : 1<p) (R : p<3)
    (q : CutCoordinates) : ℝ :=
  let r := (1+p)/2
  outgoingPhase (A.matrix r p c (by dsimp [r]; linarith) (by dsimp [r]; linarith) R.le) q

theorem actual_inherited_anchor_phases_cancel {x m y c : ℝ}
    (X : 1<x) (W : x<m) (V : m<y) (Y : y<3) (hc : 0<c)
    (A : ActualCutAnchorData) (q : CutCoordinates) :
    outgoingPhase (A.matrix x m c X.le W (V.trans Y).le) q+
      incomingPhase (A.matrix m y c (X.trans W).le V Y.le) q=0 :=
  actual_ward_matched_endpoint_phases_cancel le_rfl X W V Y le_rfl hc
    (A.step 1 x) (A.step x m) (A.step m y) (A.step y 3)
    (A.matches 1 x m) (A.matches x m y) (A.matches m y 3) q

theorem actual_inherited_outgoing_phase_is_cut_phase {x p c : ℝ}
    (X : 1<x) (W : x<p) (P : p<3) (hc : 0<c)
    (A : ActualCutAnchorData) (q : CutCoordinates) :
    outgoingPhase (A.matrix x p c X.le W P.le) q=A.cutPhase p c (X.trans W) P q := by
  let r := (1+p)/2
  let y := (p+3)/2
  have Rp : 1<r := by dsimp [r]; linarith [X.trans W]
  have Rq : r<p := by dsimp [r]; linarith [X.trans W]
  have Yp : p<y := by dsimp [y]; linarith
  have Yq : y<3 := by dsimp [y]; linarith
  have E := actual_inherited_anchor_phases_cancel X W Yp Yq hc A q
  have F := actual_inherited_anchor_phases_cancel Rp Rq Yp Yq hc A q
  change outgoingPhase (A.matrix x p c X.le W P.le) q+
    incomingPhase (A.matrix p y c (X.trans W).le Yp Yq.le) q=0 at E
  change outgoingPhase (A.matrix r p c Rp.le Rq P.le) q+
    incomingPhase (A.matrix p y c (X.trans W).le Yp Yq.le) q=0 at F
  change _=outgoingPhase (A.matrix r p c Rp.le Rq P.le) q
  linarith

theorem actual_inherited_incoming_phase_is_neg_cut_phase {p y c : ℝ}
    (P : 1<p) (W : p<y) (Y : y<3) (hc : 0<c)
    (A : ActualCutAnchorData) (q : CutCoordinates) :
    incomingPhase (A.matrix p y c P.le W Y.le) q=-A.cutPhase p c P (W.trans Y) q := by
  let x := (1+p)/2
  have X : 1<x := by dsimp [x]; linarith
  have Z : x<p := by dsimp [x]; linarith
  have E := actual_inherited_anchor_phases_cancel X Z W Y hc A q
  rw [actual_inherited_outgoing_phase_is_cut_phase X Z (W.trans Y) hc A] at E
  change A.cutPhase p c P (W.trans Y) q+incomingPhase (A.matrix p y c P.le W Y.le) q=0 at E
  linarith

theorem actual_inherited_quadratic_action_source_split {x y c : ℝ}
    (X : 1<x) (XY : x<y) (Y : y<3) (hc : 0<c)
    (A : ActualCutAnchorData) (a b : CutCoordinates) :
    let hx : 0<x := (by norm_num : (0:ℝ)<1).trans X
    stepQuadratic (A.matrix x y c X.le XY Y.le) a b=
      A.cutPhase y c (X.trans XY) Y b-A.cutPhase x c X (XY.trans Y) a+
      (b 4-a 4)^2/(2*(actualFiniteHeightStep x y c hx XY hc).tau) := by
  have S := actual_ward_step_source_endpoint_split le_rfl X XY Y le_rfl hc
    (A.step 1 x) (A.step x y) (A.step y 3) (A.matches 1 x y) (A.matches x y 3) a b
  change stepQuadratic (A.matrix x y c X.le XY Y.le) a b=
    incomingPhase (A.matrix x y c X.le XY Y.le) a+outgoingPhase (A.matrix x y c X.le XY Y.le) b+_
    at S
  rw [actual_inherited_incoming_phase_is_neg_cut_phase X XY Y hc A,
    actual_inherited_outgoing_phase_is_cut_phase X XY Y hc A] at S
  rw [sub_eq_add_neg,add_comm (A.cutPhase y c (X.trans XY) Y b)]
  exact S

#print axioms actual_inherited_anchor_phases_cancel
#print axioms actual_inherited_quadratic_action_source_split
end
end SAQG.Causal.FacetTransport
