import Gravity.Section27PillowMeasureWeight

/-! Every open quadrant of the centered normalized Haar cell is one
signed affine native rectangle, with the four quadrant boundaries
ignored only because their actual product Lebesgue measure is zero. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
open Set MeasureTheory Function
open scoped ENNReal
open SAQG.Gravity.Section27Fourier
namespace SAQG.Full.Gravity.ProductScreen
open EdgeChart LocalPoincare

def pillowHaarOpenHalf (t : Bool) : Set ℝ :=
  if t then Ioo (0:ℝ) (1/2) else Ioo (-(1:ℝ)/2) 0

def pillowHaarFace (v : Bool×Bool) : Set (ℝ×ℝ) :=
  pillowHaarOpenHalf v.1 ×ˢ pillowHaarOpenHalf v.2

def pillowHaarSheet (v : Bool×Bool) : Bool := decide (v.1=v.2)

def pillowHaarFaceChart (v : Bool×Bool) : (ℝ×ℝ)→(ℝ×ℝ) :=
  pillowSignedChart (sheetSign v.1/4,sheetSign v.2/4) v.1 v.2

theorem pillow_haar_face_measurable (v : Bool×Bool) : MeasurableSet (pillowHaarFace v) := by
  rcases v with ⟨x,y⟩
  cases x <;> cases y <;> exact measurableSet_Ioo.prod measurableSet_Ioo

private theorem side_interval (s : Bool) (x : ℝ) :
    x∈Ioo (-8:ℝ) 8 ↔ sheetSign s*(x+8)/32∈pillowHaarOpenHalf s := by
  cases s <;> simp [pillowHaarOpenHalf,sheetSign] <;>
    constructor <;> rintro ⟨ha,hb⟩ <;> exact ⟨by linarith,by linarith⟩

theorem pillow_haar_face_chart_coords (v : Bool×Bool) (q : ℝ×ℝ) :
    pillowHaarFaceChart v q=
      (sheetSign v.1*(q.1+8)/32,sheetSign v.2*(q.2+8)/32) := by
  unfold pillowHaarFaceChart
  rw [pillow_signed_chart_coordinates]
  apply Prod.ext <;> dsimp <;> ring

theorem actual_haar_face_is_affine_strict_box (v : Bool×Bool) :
    pillowHaarFaceChart v '' strictFlatBox=pillowHaarFace v := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [pillow_haar_face_chart_coords]
    exact ⟨(side_interval v.1 q.1).mp hq.1,(side_interval v.2 q.2).mp hq.2⟩
  · intro hp
    let q := (32*sheetSign v.1*p.1-8,32*sheetSign v.2*p.2-8)
    have hj (t : Bool) (u : ℝ) : sheetSign t*((32*sheetSign t*u-8)+8)/32=u := by
      cases t <;> norm_num [sheetSign]
    have hq₁ : sheetSign v.1*(q.1+8)/32=p.1 := hj v.1 p.1
    have hq₂ : sheetSign v.2*(q.2+8)/32=p.2 := hj v.2 p.2
    refine ⟨q,⟨(side_interval v.1 q.1).mpr (hq₁ ▸ hp.1),
      (side_interval v.2 q.2).mpr (hq₂ ▸ hp.2)⟩,?_⟩
    exact (pillow_haar_face_chart_coords v q).trans (Prod.ext hq₁ hq₂)

theorem actual_haar_face_pairwise_disjoint : Pairwise (Disjoint on pillowHaarFace) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hp₁ : p.1∈pillowHaarOpenHalf a := hp.1
  have hp₂ : p.2∈pillowHaarOpenHalf b := hp.2
  have hq₁ : p.1∈pillowHaarOpenHalf c := hq.1
  have hq₂ : p.2∈pillowHaarOpenHalf d := hq.2
  have h1 (u v : Bool) (r : ℝ) (hu : r∈pillowHaarOpenHalf u) (hv : r∈pillowHaarOpenHalf v) :
      u=v := by cases u <;> cases v <;> simp_all [pillowHaarOpenHalf] <;> linarith only [hu.1,hu.2,hv.1,hv.2]
  exact h (Prod.ext (h1 _ _ _ hp₁ hq₁) (h1 _ _ _ hp₂ hq₂))

theorem actual_planar_axis_level_ae (r : ℝ) :
    ∀ᵐ p : ℝ×ℝ, p.1≠r ∧ p.2≠r := by
  have H₁ : (volume : Measure (ℝ×ℝ)) {p | p.1=r}=0 := by
    rw [show {p : ℝ×ℝ | p.1=r}={r} ×ˢ univ by ext p; simp]
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) ({r} ×ˢ univ)=0
    rw [Measure.prod_prod,measure_singleton,zero_mul]
  have H₂ : (volume : Measure (ℝ×ℝ)) {p | p.2=r}=0 := by
    rw [show {p : ℝ×ℝ | p.2=r}=univ ×ˢ {r} by ext p; simp]
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (univ ×ˢ {r})=0
    rw [Measure.prod_prod,measure_singleton,mul_zero]
  exact (ae_iff.mpr (by simpa only [not_not] using H₁)).and
    (ae_iff.mpr (by simpa only [not_not] using H₂))

theorem actual_haar_face_open_union_ae :
    (⋃ v : Bool×Bool,pillowHaarFace v)=ᵐ[volume] pillowHaarCell (0,0) := by
  filter_upwards [actual_planar_axis_level_ae 0,actual_planar_axis_level_ae (1/2)]
    with p h0 hhalf
  constructor
  · intro h
    obtain ⟨v,hv⟩ := mem_iUnion.mp h
    have lh (s : Bool) (r : ℝ) (hr : r∈pillowHaarOpenHalf s) : r∈Ioc (-(1/2:ℝ)) (1/2) := by
      cases s <;> simp [pillowHaarOpenHalf] at hr <;> exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
    simpa only [pillowHaarCell,zero_sub,zero_add] using
      (show p∈Ioc (-(1/2:ℝ)) (1/2) ×ˢ Ioc (-(1/2:ℝ)) (1/2) from
        ⟨lh _ _ hv.1,lh _ _ hv.2⟩)
  · intro h
    have h' : p∈Ioc (-(1/2:ℝ)) (1/2) ×ˢ Ioc (-(1/2:ℝ)) (1/2) := by
      simpa only [pillowHaarCell,zero_sub,zero_add] using h
    have lh (r : ℝ) (hr : r∈Ioc (-(1/2:ℝ)) (1/2)) (h0' : r≠0) (hh : r≠1/2) :
        ∃ s : Bool,r∈pillowHaarOpenHalf s := by
      rcases lt_or_gt_of_ne h0' with hn|hp
      · exact ⟨false,⟨by linarith [hr.1],hn⟩⟩
      · exact ⟨true,⟨hp,lt_of_le_of_ne hr.2 hh⟩⟩
    obtain ⟨v,hv⟩ := lh _ h'.1 h0.1 hhalf.1
    obtain ⟨w,hw⟩ := lh _ h'.2 h0.2 hhalf.2
    exact mem_iUnion.mpr ⟨(v,w),hv,hw⟩

private theorem wrap_neg_plane (x : Plane) : wrap (-x)= -wrap x := by
  funext i
  change ((-(x i):ℝ) : UnitAddCircle) = -((x i : ℝ) : UnitAddCircle)
  exact AddCircle.coe_neg (p:=1)

theorem actual_pillow_haar_face_flat_readback (v : Bool×Bool) (q : ℝ×ℝ)
    (hq : q∈flatAreaBox) :
    pillowFlatTorusCover (pillowWrapPair (pillowHaarFaceChart v q))=
      concreteFlatSheet (pillowHaarSheet v) q := by
  have e := actual_pillow_flat_face_affine_readback (pillowHaarSheet v) q hq.1 hq.2
  change pillowFlatTorusCover (wrap ![(pillowHaarFaceChart v q).1,(pillowHaarFaceChart v q).2])=_
  rw [pillow_haar_face_chart_coords]
  rcases v with ⟨a,b⟩
  cases a
  · have negv : ![sheetSign false*(q.1+8)/32,sheetSign b*(q.2+8)/32] =
        -pillowFacePlane (pillowHaarSheet (false,b)) q := by
      cases b <;> ext i <;> fin_cases i <;>
        simp [pillowFacePlane,pillowHaarSheet,sheetSign] <;> ring
    change pillowFlatTorusCover (wrap ![sheetSign false*(q.1+8)/32,
      sheetSign b*(q.2+8)/32])=_
    rw [negv,wrap_neg_plane,pillow_flat_torus_cover_involution]
    exact e
  · have eqv : ![sheetSign true*(q.1+8)/32,sheetSign b*(q.2+8)/32] =
        pillowFacePlane (pillowHaarSheet (true,b)) q := by
      cases b <;> ext i <;> fin_cases i <;>
        simp [pillowFacePlane,pillowHaarSheet,sheetSign]; ring
    change pillowFlatTorusCover (wrap ![sheetSign true*(q.1+8)/32,
      sheetSign b*(q.2+8)/32])=_
    rw [eqv]
    exact e

theorem actual_flat_area_strict_box_ae (s : Bool) :
    strictFlatBox ∩ flatAreaExterior s=ᵐ[volume] flatAreaExterior s := by
  filter_upwards [actual_planar_axis_level_ae (-8),actual_planar_axis_level_ae 8] with p hl hh
  constructor
  · exact And.right
  · intro hp
    exact ⟨⟨⟨lt_of_le_of_ne hp.1.1.1 hl.1.symm,lt_of_le_of_ne hp.1.1.2 hh.1⟩,
      ⟨lt_of_le_of_ne hp.1.2.1 hl.2.symm,lt_of_le_of_ne hp.1.2.2 hh.2⟩⟩,hp⟩

#print axioms actual_haar_face_is_affine_strict_box
#print axioms actual_haar_face_pairwise_disjoint
#print axioms actual_planar_axis_level_ae
#print axioms actual_haar_face_open_union_ae
#print axioms actual_pillow_haar_face_flat_readback
#print axioms actual_flat_area_strict_box_ae
end SAQG.Full.Gravity.ProductScreen
