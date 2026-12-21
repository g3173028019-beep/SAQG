import Gravity.Section27Rectangle

/-! Actual open-edge charts of the same doubled rectangle, using the
already established roof homeomorphism. The signed inward normal is
unfolded across the seam. Its induced metric is the same Euclidean
quadratic form on both sheets. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace SAQG.Full.Gravity.ProductScreen

abbrev RoofOpenEdge (side : Bool) :=
  {q : RoofSphere // (abs (q.val.2.1))<(abs (q.val.1)) ∧ 0<sheetSign side*q.val.1}

abbrev OpenSeamDiamond := {p : ℝ×ℝ // (abs (p.1))+(abs (p.2))<1}

private theorem abs_sign_choose (side : Bool) (x : ℝ) (h : 0<sheetSign side*x) :
    sheetSign side*(abs (x))=x := by
  cases side
  · have hx : x<0 := by simpa [sheetSign] using h
    simp [sheetSign,abs_of_neg hx]
  · have hx : 0<x := by simpa [sheetSign] using h
    simp [sheetSign,abs_of_pos hx]

def roofOpenEdgeMap (side : Bool) (q : RoofOpenEdge side) : OpenSeamDiamond :=
  ⟨q.val.val.2,by
    have hn := q.val.property
    change max (abs (q.val.val.1)) (abs (q.val.val.2.1))+(abs (q.val.val.2.2))=1 at hn
    rw [max_eq_left q.property.1.le] at hn
    change (abs (q.val.val.2.1))+(abs (q.val.val.2.2))<1
    linarith only [hn,q.property.1]⟩

def roofOpenEdgeInv (side : Bool) (p : OpenSeamDiamond) : RoofOpenEdge side := by
  let x := sheetSign side*(1-(abs (p.val.2)))
  have hb : 0<1-(abs (p.val.2)) := by
    linarith only [p.property,abs_nonneg p.val.1]
  have hx : (abs (x))=1-(abs (p.val.2)) := by
    change abs (sheetSign side*(1-abs p.val.2))=_
    rw [abs_mul,sheet_sign_abs,one_mul,abs_of_pos hb]
  have hxy : (abs (p.val.1))<(abs (x)) := by
    rw [hx]; linarith only [p.property]
  have h : roofNorm (x,p.val)=1 := by
    change max (abs (x)) (abs (p.val.1))+(abs (p.val.2))=1
    rw [max_eq_left hxy.le,hx]
    ring
  have hs : 0<sheetSign side*x := by
    cases side <;> simpa [sheetSign,x] using hb
  exact ⟨⟨(x,p.val),h⟩,hxy,hs⟩

def actual_roof_open_edge_homeomorphism (side : Bool) : RoofOpenEdge side ≃ₜ OpenSeamDiamond where
  toFun := roofOpenEdgeMap side
  invFun := roofOpenEdgeInv side
  left_inv := by
    intro p
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · have hp := p.val.property
      change max (abs (p.val.val.1)) (abs (p.val.val.2.1))+(abs (p.val.val.2.2))=1 at hp
      rw [max_eq_left p.property.1.le] at hp
      have h : 1-(abs (p.val.val.2.2))=(abs (p.val.val.1)) := by linarith
      change sheetSign side*(1-(abs (p.val.val.2.2)))=p.val.val.1
      rw [h]
      exact abs_sign_choose side _ p.property.2
    · rfl
  right_inv := by intro p; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have h : Continuous (fun p : OpenSeamDiamond=>p.val.2) :=
      continuous_snd.comp continuous_subtype_val
    exact ((continuous_const.sub h.abs).const_mul (sheetSign side)).prodMk continuous_subtype_val

theorem actual_roof_open_edge_region_open (side : Bool) :
    IsOpen {q : RoofSphere | abs q.val.2.1<abs q.val.1 ∧ 0<sheetSign side*q.val.1} := by
  have hx : Continuous (fun q : RoofSphere=>q.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hy : Continuous (fun q : RoofSphere=>q.val.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have ho : IsOpen {q : RoofSphere | (0:ℝ)<sheetSign side*q.val.1} :=
    isOpen_lt continuous_const (hx.const_mul (sheetSign side))
  exact (isOpen_lt hy.abs hx.abs).inter ho

theorem actual_roof_seam_vertex_or_open_edge (q : RoofSphere) (h : q.val.2.2=0) :
    ((abs (q.val.1))=1 ∧ (abs (q.val.2.1))=1) ∨ (abs (q.val.2.1))<(abs (q.val.1)) ∨ (abs (q.val.1))<(abs (q.val.2.1)) := by
  rcases lt_trichotomy (abs (q.val.1)) (abs (q.val.2.1)) with hz | hz | hz
  · exact Or.inr (Or.inr hz)
  · have hh := q.property
    change max (abs (q.val.1)) (abs (q.val.2.1)) +(abs (q.val.2.2))=1 at hh
    rw [hz,max_self,h,abs_zero,add_zero] at hh
    exact Or.inl ⟨hz.trans hh,hh⟩
  · exact Or.inr (Or.inl hz)

theorem actual_roof_edge_is_signed_flat_unfolding {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (sheet : Bool) (p : Rect a b) (h : (abs (p.2.val/b))<(abs (p.1.val/a))) :
    a*(rawRoof (sheet,p)).2.2=sheetSign sheet*(a-(abs (p.1.val))) ∧
    b*(rawRoof (sheet,p)).2.1=p.2.val := by
  constructor
  · change a*(sheetSign sheet*(1-max (abs (p.1.val/a)) (abs (p.2.val/b))))=_
    rw [max_eq_left h.le,abs_div,abs_of_pos ha]
    field_simp [ha.ne'] <;> ring
  · change b*(p.2.val/b)=p.2.val
    field_simp [hb.ne']

theorem actual_edge_unfolding_same_metric (side sheet : Bool) (a b du dv : ℝ) :
    (sheetSign side*sheetSign sheet*a*dv)^2+(b*du)^2=a^2*dv^2+b^2*du^2 := by
  cases side <;> cases sheet <;> norm_num [sheetSign] <;> ring

def roofSwapXY (q : RoofSphere) : RoofSphere :=
  ⟨(q.val.2.1,(q.val.1,q.val.2.2)),by
    have h := q.property
    change max (abs q.val.2.1) (abs q.val.1)+abs q.val.2.2=1
    rw [max_comm]
    exact h⟩

def actual_roof_horizontal_vertical_swap : RoofSphere ≃ₜ RoofSphere where
  toFun := roofSwapXY
  invFun := roofSwapXY
  left_inv := by rintro ⟨⟨x,y,z⟩,hx⟩; rfl
  right_inv := by rintro ⟨⟨x,y,z⟩,hx⟩; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hz : Continuous (fun q : RoofSphere=>q.val.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    have hx : Continuous (fun q : RoofSphere=>q.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have hy : Continuous (fun q : RoofSphere=>q.val.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    exact hy.prodMk (hx.prodMk hz)
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hz : Continuous (fun q : RoofSphere=>q.val.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    have hx : Continuous (fun q : RoofSphere=>q.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have hy : Continuous (fun q : RoofSphere=>q.val.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    exact hy.prodMk (hx.prodMk hz)

#print axioms actual_roof_open_edge_homeomorphism
#print axioms actual_roof_open_edge_region_open
#print axioms actual_roof_seam_vertex_or_open_edge
#print axioms actual_roof_edge_is_signed_flat_unfolding
#print axioms actual_edge_unfolding_same_metric
#print axioms actual_roof_horizontal_vertical_swap
end SAQG.Full.Gravity.ProductScreen
