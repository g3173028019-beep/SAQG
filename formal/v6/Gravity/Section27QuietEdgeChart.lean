import Gravity.Section27FlatIntegralTransport
import Gravity.Section27OpenSeam

/-! Literal tangent/signed-inward-normal coordinates for both orientations
of the original doubled-square flat edge. The inverse uses both native
sheet injections and agrees at the glued edge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Topology MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen.EdgeChart

open LocalPoincare

local instance : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance : BorelSpace FourCoreScreen := ⟨rfl⟩

def axisSwap (xNormal : Bool) (p : ℝ×ℝ) : ℝ×ℝ :=
  if xNormal then p.swap else p

theorem axisSwap_invol (k : Bool) (p : ℝ×ℝ) : axisSwap k (axisSwap k p)=p := by
  cases k <;> rfl

theorem axisSwap_continuous (k : Bool) : Continuous (axisSwap k) := by
  cases k
  · exact continuous_id
  · exact continuous_swap

def edgeNative (axis side sheet : Bool) (z : ℝ×ℝ) : ℝ×ℝ :=
  axisSwap axis (z.1,sheetSign side*(8-sheetSign sheet*z.2))

def edgeUnfoldNative (axis side sheet : Bool) (w : ℝ×ℝ) : ℝ×ℝ :=
  ((axisSwap axis w).1,sheetSign sheet*(8-sheetSign side*(axisSwap axis w).2))

theorem edgeNative_continuous (axis side sheet : Bool) : Continuous (edgeNative axis side sheet) :=
  (axisSwap_continuous axis).comp
    (continuous_fst.prodMk
      ((continuous_const.sub (continuous_snd.const_mul (sheetSign sheet))).const_mul (sheetSign side)))

theorem edgeUnfoldNative_continuous (axis side sheet : Bool) :
    Continuous (edgeUnfoldNative axis side sheet) :=
  (continuous_fst.prodMk
    ((continuous_const.sub (continuous_snd.const_mul (sheetSign side))).const_mul (sheetSign sheet))).comp
      (axisSwap_continuous axis)

private theorem sign_sq_apply (s : Bool) (x : ℝ) : sheetSign s*(sheetSign s*x)=x := by
  cases s <;> simp [sheetSign]

private theorem sign_abs_apply (s : Bool) (x : ℝ) (hx : 0≤sheetSign s*x) :
    sheetSign s*x=|x| := by
  cases s
  · have hp : x≤0 := by simpa [sheetSign] using hx
    simp [sheetSign,abs_of_nonpos hp]
  · have hp : 0≤x := by simpa [sheetSign] using hx
    simp [sheetSign,abs_of_nonneg hp]

private theorem eq_sign_abs_apply (s : Bool) (x : ℝ) (hx : 0≤sheetSign s*x) :
    sheetSign s*|x|=x := by
  rw [←sign_abs_apply s x hx,sign_sq_apply]

theorem edgeNative_left_inverse (axis side sheet : Bool) (z : ℝ×ℝ) :
    edgeUnfoldNative axis side sheet (edgeNative axis side sheet z)=z := by
  unfold edgeNative edgeUnfoldNative
  rw [axisSwap_invol]
  apply Prod.ext
  · rfl
  · dsimp only
    rw [sign_sq_apply,sub_sub_cancel,sign_sq_apply]

theorem edgeNative_right_inverse (axis side sheet : Bool) (w : ℝ×ℝ) :
    edgeNative axis side sheet (edgeUnfoldNative axis side sheet w)=w := by
  unfold edgeNative edgeUnfoldNative
  dsimp only
  rw [sign_sq_apply,sub_sub_cancel,sign_sq_apply,Prod.mk.eta,axisSwap_invol]

def roofTanNorm (axis : Bool) (p : FourCoreScreen) : ℝ×ℝ :=
  axisSwap axis ((specimenRoof p).val.1,(specimenRoof p).val.2.1)

def roofSignedDepth (p : FourCoreScreen) : ℝ := (specimenRoof p).val.2.2

private theorem actual_roof_continuous : Continuous specimenRoof :=
  (actual_double_rectangle_roof_homeo (a:=8) (b:=8) (by norm_num) (by norm_num)).continuous

theorem roofTanNorm_continuous (axis : Bool) : Continuous (roofTanNorm axis) := by
  have hv := continuous_subtypeVal.comp actual_roof_continuous
  exact (axisSwap_continuous axis).comp
    ((continuous_fst.comp hv).prodMk (continuous_fst.comp (continuous_snd.comp hv)))

theorem roofSignedDepth_continuous : Continuous roofSignedDepth :=
  continuous_snd.comp (continuous_snd.comp (continuous_subtypeVal.comp actual_roof_continuous))

def edgeCoords (axis : Bool) (p : FourCoreScreen) : ℝ×ℝ :=
  (8*(roofTanNorm axis p).1,8*roofSignedDepth p)

theorem edgeCoords_continuous (axis : Bool) : Continuous (edgeCoords axis) :=
  ((continuous_fst.comp (roofTanNorm_continuous axis)).const_mul 8).prodMk
    (roofSignedDepth_continuous.const_mul 8)

def edgeWedge (axis side : Bool) : Set FourCoreScreen :=
  {p | abs (roofTanNorm axis p).1<abs (roofTanNorm axis p).2 ∧
    0<sheetSign side*(roofTanNorm axis p).2}

theorem edgeWedge_open (axis side : Bool) : IsOpen (edgeWedge axis side) := by
  have ht := continuous_fst.comp (roofTanNorm_continuous axis)
  have hn := continuous_snd.comp (roofTanNorm_continuous axis)
  exact (isOpen_lt ht.abs hn.abs).inter
    (isOpen_lt (continuous_const (y:=(0:ℝ))) (hn.const_mul (sheetSign side)))

def physicalEdgeDiamond : Set (ℝ×ℝ) := {z | |z.1|+|z.2|<8}

private theorem physicalEdgeDiamond_open : IsOpen physicalEdgeDiamond :=
  isOpen_lt (continuous_fst.abs.add continuous_snd.abs) continuous_const

def edgeIntoQuiet (axis side : Bool) (z : ℝ×ℝ) : FourCoreScreen :=
  if 0≤z.2 then concreteFlatSheet true (edgeNative axis side true z)
  else concreteFlatSheet false (edgeNative axis side false z)

private theorem native_sheet_glued_at_edge (axis side : Bool) (u : ℝ) :
    concreteFlatSheet true (edgeNative axis side true (u,0))=
    concreteFlatSheet false (edgeNative axis side false (u,0)) := by
  have hw : edgeNative axis side true (u,0)=edgeNative axis side false (u,0) := by
    simp [edgeNative]
  rw [hw]
  unfold concreteFlatSheet
  apply Quotient.sound
  refine ⟨rfl,Or.inr ?_⟩
  let m := max (-8:ℝ) (min 8 u)
  have hm₁ : -8≤m := le_max_left _ _
  have hm₂ : m≤8 := max_le (by norm_num) (min_le_left _ _)
  have hb : abs (m/8)≤1 := abs_le.mpr ⟨by linarith only [hm₁],by linarith only [hm₂]⟩
  cases axis <;> cases side
  · have hp : edgeNative false false false (u,0)=(u,-8) := by
      norm_num [edgeNative,axisSwap,sheetSign]
    rw [hp]
    change max (abs (m/8)) (abs (max (-8:ℝ) (min 8 (-8))/8))=1
    have h : abs (max (-8:ℝ) (min 8 (-8))/8)=1 := by norm_num
    rw [h,max_eq_right hb]
  · have hp : edgeNative false true false (u,0)=(u,8) := by
      norm_num [edgeNative,axisSwap,sheetSign]
    rw [hp]
    change max (abs (m/8)) (abs (max (-8:ℝ) (min 8 8)/8))=1
    have h : abs (max (-8:ℝ) (min 8 8)/8)=1 := by norm_num
    rw [h,max_eq_right hb]
  · have hp : edgeNative true false false (u,0)=(-8,u) := by
      norm_num [edgeNative,axisSwap,sheetSign]
    rw [hp]
    change max (abs (max (-8:ℝ) (min 8 (-8))/8)) (abs (m/8))=1
    have h : abs (max (-8:ℝ) (min 8 (-8))/8)=1 := by norm_num
    rw [h,max_eq_left hb]
  · have hp : edgeNative true true false (u,0)=(8,u) := by
      norm_num [edgeNative,axisSwap,sheetSign]
    rw [hp]
    change max (abs (max (-8:ℝ) (min 8 8)/8)) (abs (m/8))=1
    have h : abs (max (-8:ℝ) (min 8 8)/8)=1 := by norm_num
    rw [h,max_eq_left hb]

theorem edgeIntoQuiet_continuous (axis side : Bool) : Continuous (edgeIntoQuiet axis side) := by
  have hp := (actual_concrete_flat_sheet_continuous true).comp (edgeNative_continuous axis side true)
  have hn := (actual_concrete_flat_sheet_continuous false).comp (edgeNative_continuous axis side false)
  exact hp.if_le hn (continuous_const (y:=(0:ℝ))) continuous_snd (fun z hz => by
    have h : z=(z.1,0) := Prod.ext rfl hz.symm
    rw [h]
    exact native_sheet_glued_at_edge axis side z.1)

def closedHalfEdge (sheet : Bool) : Set (ℝ×ℝ) := {z | 0≤sheetSign sheet*z.2}

theorem closedHalfEdge_measurable (sheet : Bool) : MeasurableSet (closedHalfEdge sheet) :=
  (isClosed_le (continuous_const (y:=(0:ℝ))) (continuous_snd.const_mul _)).measurableSet

theorem edgeIntoQuiet_on_half (axis side sheet : Bool) (z : ℝ×ℝ) (hz : z∈closedHalfEdge sheet) :
    edgeIntoQuiet axis side z=concreteFlatSheet sheet (edgeNative axis side sheet z) := by
  cases sheet
  · have hh : z.2≤0 := by simpa [closedHalfEdge,sheetSign] using hz
    rcases hh.eq_or_lt with he|he
    · have h : z=(z.1,0) := Prod.ext rfl he
      rw [h]
      change (if 0≤(0:ℝ) then _ else _)=_
      rw [ite_eq_left le_rfl]
      exact native_sheet_glued_at_edge axis side z.1
    · exact ite_eq_right (not_le.mpr he)
  · have hh : 0≤z.2 := by simpa [closedHalfEdge,sheetSign] using hz
    exact ite_eq_left hh

private theorem concrete_sheet_rep (sheet : Bool) (w : ℝ×ℝ) (hw : w∈flatAreaBox) :
    let q : Rect 8 8 := (⟨w.1,hw.1⟩,⟨w.2,hw.2⟩)
    concreteFlatSheet sheet w=Quotient.mk (rectangleSeam 8 8) (sheet,q) := by
  dsimp only
  unfold concreteFlatSheet
  apply Quotient.sound
  refine ⟨Prod.ext (Subtype.ext ?_) (Subtype.ext ?_),Or.inl rfl⟩
  · change max (-8:ℝ) (min 8 w.1)=w.1
    rw [min_eq_right hw.1.2,max_eq_right hw.1.1]
  · change max (-8:ℝ) (min 8 w.2)=w.2
    rw [min_eq_right hw.2.2,max_eq_right hw.2.1]

private theorem orient_box (k : Bool) (w : ℝ×ℝ) : axisSwap k w∈flatAreaBox ↔ w∈flatAreaBox := by
  cases k
  · rfl
  · exact and_comm

private theorem orient_roof_flat_sheet
    (axis sheet : Bool) (w : ℝ×ℝ) (hw : w∈flatAreaBox) :
    roofTanNorm axis (concreteFlatSheet sheet w)=((axisSwap axis w).1/8,(axisSwap axis w).2/8) := by
  rw [concrete_sheet_rep sheet w hw]
  cases axis <;> rfl

private theorem depth_roof_flat_sheet
    (axis sheet : Bool) (w : ℝ×ℝ) (hw : w∈flatAreaBox) :
    roofSignedDepth (concreteFlatSheet sheet w)=sheetSign sheet*
      (1-max (abs ((axisSwap axis w).1/8)) (abs ((axisSwap axis w).2/8))) := by
  rw [concrete_sheet_rep sheet w hw]
  cases axis
  · rfl
  · simp only [axisSwap,ite_true]
    change sheetSign sheet*(1-max (abs (w.1/8)) (abs (w.2/8)))=
      sheetSign sheet*(1-max (abs (w.2/8)) (abs (w.1/8)))
    rw [max_comm]

theorem actual_edge_half_native_box (axis side sheet : Bool) (z : ℝ×ℝ)
    (hd : z∈physicalEdgeDiamond) (hh : z∈closedHalfEdge sheet) :
    edgeNative axis side sheet z∈flatAreaBox := by
  unfold edgeNative
  rw [orient_box]
  change |z.1|+|z.2|<8 at hd
  have hsg := sign_abs_apply sheet z.2 hh
  rw [hsg]
  have h1 : |z.1|≤8 := by linarith only [hd,abs_nonneg z.2]
  have h2 : 0≤8-|z.2| := by linarith only [hd,abs_nonneg z.1]
  have h3 : |sheetSign side*(8-|z.2|)|≤8 := by
    rw [abs_mul,sheet_sign_abs,one_mul,abs_of_nonneg h2]
    linarith only [abs_nonneg z.2]
  exact ⟨abs_le.mp h1,abs_le.mp h3⟩

theorem actual_edge_half_wedge_coords (axis side sheet : Bool) (z : ℝ×ℝ)
    (hd : z∈physicalEdgeDiamond) (hh : z∈closedHalfEdge sheet) :
    let p := concreteFlatSheet sheet (edgeNative axis side sheet z)
    p∈edgeWedge axis side ∧ edgeCoords axis p=z := by
  dsimp only
  let w := edgeNative axis side sheet z
  have hw := actual_edge_half_native_box axis side sheet z hd hh
  have hOr : axisSwap axis w=(z.1,sheetSign side*(8-|z.2|)) := by
    unfold w edgeNative
    rw [axisSwap_invol,sign_abs_apply sheet z.2 hh]
  have hn := orient_roof_flat_sheet axis sheet w hw
  have hz := depth_roof_flat_sheet axis sheet w hw
  rw [hOr] at hn hz
  have hd' : |z.1|+|z.2|<8 := hd
  have hR : 0<8-|z.2| := by linarith only [hd',abs_nonneg z.1]
  have hT : abs (z.1/8)<abs (sheetSign side*(8-|z.2|)/8) := by
    rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8),abs_mul,sheet_sign_abs,one_mul,
      abs_of_pos hR]
    linarith only [hd']
  have hN : 0<sheetSign side*(sheetSign side*(8-|z.2|)/8) := by
    cases side <;> simp [sheetSign] <;> linarith only [hR]
  have hZ : 8*roofSignedDepth (concreteFlatSheet sheet w)=z.2 := by
    dsimp only at hz hT
    rw [hz,max_eq_right hT.le,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8),
      abs_mul,sheet_sign_abs,one_mul,abs_of_pos hR]
    calc
      8*(sheetSign sheet*(1-(8-|z.2|)/8))=sheetSign sheet*|z.2| := by ring
      _=z.2 := eq_sign_abs_apply sheet z.2 hh
  refine ⟨?_,?_⟩
  · change abs (roofTanNorm axis (concreteFlatSheet sheet w)).1 <
      abs (roofTanNorm axis (concreteFlatSheet sheet w)).2 ∧
      0<sheetSign side*(roofTanNorm axis (concreteFlatSheet sheet w)).2
    rw [hn]
    exact ⟨hT,hN⟩
  · unfold edgeCoords
    change (8*(roofTanNorm axis (concreteFlatSheet sheet w)).1,
      8*roofSignedDepth (concreteFlatSheet sheet w))=z
    rw [hn,hZ]
    apply Prod.ext
    · dsimp only
      ring
    · rfl

theorem actual_edge_wedge_native_roundtrip (axis side sheet : Bool) (w : ℝ×ℝ)
    (hw : w∈flatAreaBox) (hW : concreteFlatSheet sheet w∈edgeWedge axis side) :
    let z := edgeCoords axis (concreteFlatSheet sheet w)
    z∈closedHalfEdge sheet ∧ z∈physicalEdgeDiamond ∧ edgeNative axis side sheet z=w := by
  dsimp only
  let q := axisSwap axis w
  let z := edgeCoords axis (concreteFlatSheet sheet w)
  have hq : q∈flatAreaBox := (orient_box axis w).mpr hw
  have hn := orient_roof_flat_sheet axis sheet w hw
  have hZ := depth_roof_flat_sheet axis sheet w hw
  have hT : abs (q.1/8)<abs (q.2/8) := by
    rcases hW with ⟨h,_⟩
    change abs (roofTanNorm axis (concreteFlatSheet sheet w)).1 <
      abs (roofTanNorm axis (concreteFlatSheet sheet w)).2 at h
    rw [hn] at h
    exact h
  have hsign : 0≤sheetSign side*q.2 := by
    rcases hW with ⟨_,h⟩
    change 0<sheetSign side*(roofTanNorm axis (concreteFlatSheet sheet w)).2 at h
    rw [hn] at h
    cases side <;> simp [sheetSign] at h ⊢ <;> linarith only [h]
  have ht : abs q.1<abs q.2 := by
    rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)] at hT
    linarith only [hT]
  have hZ2 : z.2=sheetSign sheet*(8-|q.2|) := by
    change 8*roofSignedDepth (concreteFlatSheet sheet w)=_
    rw [hZ,max_eq_right hT.le,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
    ring
  have hz1 : z.1=q.1 := by
    change 8*(roofTanNorm axis (concreteFlatSheet sheet w)).1=_
    rw [hn]
    dsimp only
    ring
  have hR : 0≤8-|q.2| := sub_nonneg.mpr (abs_le.mpr hq.2)
  have hh : z∈closedHalfEdge sheet := by
    change 0≤sheetSign sheet*z.2
    rw [hZ2,sign_sq_apply]
    exact hR
  refine ⟨hh,?_,?_⟩
  · change |z.1|+|z.2|<8
    rw [hz1,hZ2,abs_mul,sheet_sign_abs,one_mul,abs_of_nonneg hR]
    linarith only [ht]
  · change edgeNative axis side sheet z=w
    unfold edgeNative
    rw [hz1,hZ2,sign_sq_apply,sub_sub_cancel,eq_sign_abs_apply side q.2 hsign]
    change axisSwap axis (axisSwap axis w)=w
    exact axisSwap_invol axis w

def quietExterior : Set FourCoreScreen :=
  ⋂ v : Bool×Bool, {p | resolvedCutoffSquare<actual_corner_dist_sq 8 8 v.1 v.2 p}

theorem quietExterior_open : IsOpen quietExterior :=
  isOpen_iInter_of_finite (fun v=>isOpen_lt continuous_const
    (actual_corner_dist_sq_continuous 8 8 v.1 v.2))

def safeEdgeDomain (axis side : Bool) : Set (ℝ×ℝ) :=
  physicalEdgeDiamond ∩ edgeIntoQuiet axis side ⁻¹' quietExterior

theorem safeEdgeDomain_open (axis side : Bool) : IsOpen (safeEdgeDomain axis side) :=
  physicalEdgeDiamond_open.inter (quietExterior_open.preimage (edgeIntoQuiet_continuous axis side))

def quietEdgeRegion (axis side : Bool) (B : Set (ℝ×ℝ)) : Set FourCoreScreen :=
  edgeWedge axis side ∩ (edgeCoords axis ⁻¹' B ∩ quietExterior)

theorem quietEdgeRegion_open (axis side : Bool) {B : Set (ℝ×ℝ)} (hB : IsOpen B) :
    IsOpen (quietEdgeRegion axis side B) :=
  (edgeWedge_open axis side).inter
    ((hB.preimage (edgeCoords_continuous axis)).inter quietExterior_open)

theorem quietEdgeRegion_measurable (axis side : Bool) {B : Set (ℝ×ℝ)} (hB : MeasurableSet B) :
    MeasurableSet (quietEdgeRegion axis side B) :=
  (edgeWedge_open axis side).measurableSet.inter
    (((edgeCoords_continuous axis).measurable hB).inter quietExterior_open.measurableSet)

theorem original_edge_half_measure_preimage
    (axis side sheet : Bool) {B : Set (ℝ×ℝ)} (hB : B⊆safeEdgeDomain axis side) :
    (concreteFlatSheet sheet ⁻¹' quietEdgeRegion axis side B)∩flatAreaExterior sheet =
      edgeNative axis side sheet '' (B∩closedHalfEdge sheet) := by
  ext w
  constructor
  · rintro ⟨⟨hwedge,hZ,_⟩,hw⟩
    let z := edgeCoords axis (concreteFlatSheet sheet w)
    obtain ⟨hh,_,hNative⟩ := actual_edge_wedge_native_roundtrip axis side sheet w hw.1 hwedge
    exact ⟨z,⟨hZ,hh⟩,hNative⟩
  · rintro ⟨z,⟨hz,hh⟩,rfl⟩
    obtain ⟨hd,he⟩ := hB hz
    have he' : concreteFlatSheet sheet (edgeNative axis side sheet z)∈quietExterior := by
      change edgeIntoQuiet axis side z∈quietExterior at he
      rwa [edgeIntoQuiet_on_half axis side sheet z hh] at he
    obtain ⟨hwedge,hEq⟩ := actual_edge_half_wedge_coords axis side sheet z hd hh
    refine ⟨⟨hwedge,?_,he'⟩,actual_edge_half_native_box axis side sheet z hd hh,?_⟩
    · change edgeCoords axis (concreteFlatSheet sheet (edgeNative axis side sheet z))∈B
      rwa [hEq]
    · exact mem_iInter.mpr (fun v=>mem_iInter.mp he' v)

#print axioms edgeIntoQuiet_continuous
#print axioms actual_edge_half_wedge_coords
#print axioms actual_edge_wedge_native_roundtrip
#print axioms quietEdgeRegion_open
#print axioms safeEdgeDomain_open
#print axioms original_edge_half_measure_preimage
end SAQG.Full.Gravity.ProductScreen.EdgeChart
