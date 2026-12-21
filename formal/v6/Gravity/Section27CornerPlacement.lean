import Gravity.Section27CornerSeam

/-! Place each actual sewn quadrant-disk chart into its designated
corner of the original double rectangle. The admissible radius is
less than the half-side lengths and the coordinate change preserves
the corner distance. Detected seams are exactly the original
rectangle boundary seams. -/
noncomputable section
set_option autoImplicit false
open Topology Set
namespace SAQG.Full.Gravity.ProductScreen

def rectangleToCorner {a b : ℝ} (s t : Bool) (z : Rect a b) : ℝ×ℝ :=
  (a-sheetSign s*z.1.val,b-sheetSign t*z.2.val)

def actual_corner_dist_sq (a b : ℝ) (s t : Bool) : DoubleRect a b→ℝ :=
  Quotient.lift (fun p=>cornerNormSq (rectangleToCorner s t p.2))
    (fun p q h=>congrArg (fun z=>cornerNormSq (rectangleToCorner s t z)) h.1)

theorem actual_corner_dist_sq_continuous (a b : ℝ) (s t : Bool) :
    Continuous (actual_corner_dist_sq a b s t) := by
  apply Continuous.quotient_lift
  have hx : Continuous (fun z : Bool×Rect a b=>z.2.1.val) :=
    (continuous_subtype_val.comp continuous_fst).comp continuous_snd
  have hy : Continuous (fun z : Bool×Rect a b=>z.2.2.val) :=
    (continuous_subtype_val.comp continuous_snd).comp continuous_snd
  exact ((continuous_const.sub (hx.const_mul (sheetSign s))).pow 2).add
    ((continuous_const.sub (hy.const_mul (sheetSign t))).pow 2)

private theorem deltas_nonnegative {a b : ℝ} (s t : Bool) (z : Rect a b) :
    0≤(rectangleToCorner s t z).1 ∧ 0≤(rectangleToCorner s t z).2 := by
  have hx := z.1.property
  have hy := z.2.property
  constructor
  · cases s <;> simp [rectangleToCorner,sheetSign] <;> linarith only [hx.1,hx.2]
  · cases t <;> simp [rectangleToCorner,sheetSign] <;> linarith only [hy.1,hy.2]

private theorem quarterCoordinate_bounds {R a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hA : R≤a^2) (hB : R≤b^2) (p : QuarterDisc R) :
    p.val.1≤a ∧ p.val.2≤b := by
  have hc : p.val.1^2+p.val.2^2≤R := p.property.2.2
  exact ⟨(sq_le_sq₀ p.property.1 ha.le).mp (by nlinarith only [hc,hA,sq_nonneg p.val.2]),
    (sq_le_sq₀ p.property.2.1 hb.le).mp (by nlinarith only [hc,hB,sq_nonneg p.val.1])⟩

def placeCornerPoint {a b R : ℝ} (ha : 0<a) (hb : 0<b)
    (hA : R≤a^2) (hB : R≤b^2) (s t : Bool) (p : QuarterDisc R) : Rect a b :=
  (⟨sheetSign s*(a-p.val.1),by
    have h := (quarterCoordinate_bounds ha hb hA hB p).1
    have hx := p.property.1
    cases s <;> simp [sheetSign] <;> constructor <;> linarith only [hx,h,ha]⟩,
   ⟨sheetSign t*(b-p.val.2),by
    have h := (quarterCoordinate_bounds ha hb hA hB p).2
    have hx := p.property.2.1
    cases t <;> simp [sheetSign] <;> constructor <;> linarith only [hx,h,hb]⟩)

theorem actual_corner_coordinate_preserved {a b R : ℝ} (ha : 0<a) (hb : 0<b)
    (hA : R≤a^2) (hB : R≤b^2) (s t : Bool) (p : QuarterDisc R) :
    rectangleToCorner s t (placeCornerPoint ha hb hA hB s t p)=p.val := by
  apply Prod.ext
  · cases s <;> simp [rectangleToCorner,placeCornerPoint,sheetSign] <;> ring
  · cases t <;> simp [rectangleToCorner,placeCornerPoint,sheetSign] <;> ring

theorem actual_corner_placement_boundary_iff {a b R : ℝ} (ha : 0<a) (hb : 0<b)
    (hA : R≤a^2) (hB : R≤b^2) (s t : Bool) (p : QuarterDisc R) :
    rectRadius a b (placeCornerPoint ha hb hA hB s t p)=1 ↔ p.val.1*p.val.2=0 := by
  have hbds := quarterCoordinate_bounds ha hb hA hB p
  have hx : 0≤(a-p.val.1)/a := div_nonneg (sub_nonneg.mpr hbds.1) ha.le
  have hy : 0≤(b-p.val.2)/b := div_nonneg (sub_nonneg.mpr hbds.2) hb.le
  have ha₁ : (a-p.val.1)/a≤1 := (div_le_one ha).mpr (by linarith only [p.property.1])
  have hb₁ : (b-p.val.2)/b≤1 := (div_le_one hb).mpr (by linarith only [p.property.2.1])
  have ex : |(placeCornerPoint ha hb hA hB s t p).1.val/a|=(a-p.val.1)/a := by
    change |(sheetSign s*(a-p.val.1))/a|=(a-p.val.1)/a
    rw [mul_div_assoc,abs_mul,sheet_sign_abs,one_mul,abs_of_nonneg hx]
  have ey : |(placeCornerPoint ha hb hA hB s t p).2.val/b|=(b-p.val.2)/b := by
    change |(sheetSign t*(b-p.val.2))/b|=(b-p.val.2)/b
    rw [mul_div_assoc,abs_mul,sheet_sign_abs,one_mul,abs_of_nonneg hy]
  rw [rectRadius,boxRadius,ex,ey,mul_eq_zero]
  have eX : (a-p.val.1)/a=1 ↔ p.val.1=0 := by
    rw [div_eq_iff ha.ne']; constructor <;> intro h <;> linarith
  have eY : (b-p.val.2)/b=1 ↔ p.val.2=0 := by
    rw [div_eq_iff hb.ne']; constructor <;> intro h <;> linarith
  constructor
  · intro h
    rcases le_total ((a-p.val.1)/a) ((b-p.val.2)/b) with hxy|hyx
    · exact Or.inr (eY.mp (by simpa only [max_eq_right hxy] using h))
    · exact Or.inl (eX.mp (by simpa only [max_eq_left hyx] using h))
  · rintro (h|h)
    · rw [eX.mpr h,max_eq_left hb₁]
    · rw [eY.mpr h,max_eq_right ha₁]

def actualPlaceCorner {a b R : ℝ} (ha : 0<a) (hb : 0<b)
    (hA : R≤a^2) (hB : R≤b^2) (s t : Bool) :
    FoldedCorner R→{z : DoubleRect a b // actual_corner_dist_sq a b s t z≤R} :=
  Quotient.lift (fun p : Bool×QuarterDisc R=>
      ⟨Quotient.mk _ (p.1,placeCornerPoint ha hb hA hB s t p.2),by
        change cornerNormSq (rectangleToCorner s t (placeCornerPoint ha hb hA hB s t p.2))≤R
        rw [actual_corner_coordinate_preserved]
        exact p.2.property.2.2⟩)
    (by
      rintro ⟨pₛ,p⟩ ⟨qₛ,q⟩ ⟨he,h⟩
      change p=q at he
      subst q
      apply Subtype.ext
      apply Quotient.sound
      refine ⟨rfl,?_⟩
      change pₛ=qₛ ∨ rectRadius a b (placeCornerPoint ha hb hA hB s t p)=1
      exact h.imp id (actual_corner_placement_boundary_iff ha hb hA hB s t p).mpr)

theorem actualPlaceCorner_bijective {a b R : ℝ} (ha : 0<a) (hb : 0<b)
    (hA : R≤a^2) (hB : R≤b^2) (s t : Bool) :
    Function.Bijective (actualPlaceCorner ha hb hA hB s t) := by
  constructor
  · intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro ⟨pₛ,p⟩ ⟨qₛ,q⟩ h
    have he := Quotient.exact (congrArg Subtype.val h)
    have ht : placeCornerPoint ha hb hA hB s t p=placeCornerPoint ha hb hA hB s t q := he.1
    have hq := congrArg (rectangleToCorner s t) ht
    rw [actual_corner_coordinate_preserved,actual_corner_coordinate_preserved] at hq
    have heq : p=q := Subtype.ext hq
    subst q
    apply Quotient.sound
    refine ⟨rfl,?_⟩
    exact he.2.imp id (actual_corner_placement_boundary_iff ha hb hA hB s t p).mp
  · rintro ⟨z,hz⟩
    revert hz
    refine Quotient.inductionOn z ?_
    intro ⟨m,q⟩ h
    have h' := deltas_nonnegative s t q
    let p : QuarterDisc R := ⟨rectangleToCorner s t q,h'.1,h'.2,h⟩
    refine ⟨Quotient.mk _ (m,p),?_⟩
    apply Subtype.ext
    change Quotient.mk (rectangleSeam a b) (m,placeCornerPoint ha hb hA hB s t p)=Quotient.mk _ (m,q)
    suffices he : placeCornerPoint ha hb hA hB s t p=q by rw [he]
    apply Prod.ext
    · apply Subtype.ext
      cases s <;> simp [p,placeCornerPoint,rectangleToCorner,sheetSign] <;> ring
    · apply Subtype.ext
      cases t <;> simp [p,placeCornerPoint,rectangleToCorner,sheetSign] <;> ring

theorem actualPlaceCorner_continuous {a b R : ℝ} (ha : 0<a) (hb : 0<b)
    (hA : R≤a^2) (hB : R≤b^2) (s t : Bool) :
    Continuous (actualPlaceCorner ha hb hA hB s t) := by
  apply Continuous.quotient_lift
  apply Continuous.subtype_mk
  apply continuous_quotient_mk'.comp
  apply continuous_fst.prodMk
  have hx : Continuous (fun z : Bool×QuarterDisc R=>z.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hy : Continuous (fun z : Bool×QuarterDisc R=>z.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact (continuous_const.sub hx).const_mul (sheetSign s)
  · apply Continuous.subtype_mk
    exact (continuous_const.sub hy).const_mul (sheetSign t)

def original_corner_patch_to_disk {a b R : ℝ} (ha : 0<a) (hb : 0<b) (hR : 0≤R)
    (hA : R≤a^2) (hB : R≤b^2) (s t : Bool) :
    {z : DoubleRect a b // actual_corner_dist_sq a b s t z≤R} ≃ₜ CornerDisc R := by
  letI : CompactSpace (QuarterDisc R) := isCompact_iff_compactSpace.mp (quarterDisc_isCompact R hR)
  letI : T2Space (DoubleRect a b) := (original_double_rectangle_is_sphere ha hb).symm.t2Space
  let E := Equiv.ofBijective (actualPlaceCorner ha hb hA hB s t)
    (actualPlaceCorner_bijective ha hb hA hB s t)
  let hE := Continuous.homeoOfEquivCompactToT2 (f:=E) (actualPlaceCorner_continuous ha hb hA hB s t)
  exact hE.symm.trans (actual_folded_corner_disk_homeomorphism hR)

theorem original_corner_strict_interior_is_open (a b R : ℝ) (s t : Bool) :
    IsOpen {z : DoubleRect a b | actual_corner_dist_sq a b s t z<R} :=
  isOpen_lt (actual_corner_dist_sq_continuous a b s t) continuous_const

theorem actual_distinct_rectangle_core_patches_disjoint {a b R : ℝ}
    (ha : 0<a) (hb : 0<b) (hA : R<a^2) (hB : R<b^2)
    (s t s' t' : Bool) (different : s≠s' ∨ t≠t') :
    Disjoint {z : DoubleRect a b | actual_corner_dist_sq a b s t z≤R}
      {z : DoubleRect a b | actual_corner_dist_sq a b s' t' z≤R} := by
  rw [Set.disjoint_left]
  intro g
  refine Quotient.inductionOn g ?_
  intro ⟨m,z⟩ hp hq
  change (a-sheetSign s*z.1.val)^2+(b-sheetSign t*z.2.val)^2≤R at hp
  change (a-sheetSign s'*z.1.val)^2+(b-sheetSign t'*z.2.val)^2≤R at hq
  have hpx0 : 0≤a-sheetSign s*z.1.val := (deltas_nonnegative s t z).1
  have hqx0 : 0≤a-sheetSign s'*z.1.val := (deltas_nonnegative s' t' z).1
  have hpy0 : 0≤b-sheetSign t*z.2.val := (deltas_nonnegative s t z).2
  have hqy0 : 0≤b-sheetSign t'*z.2.val := (deltas_nonnegative s' t' z).2
  have hpx : a-sheetSign s*z.1.val<a := (sq_lt_sq₀ hpx0 ha.le).mp
    (lt_of_le_of_lt (by nlinarith only [hp,sq_nonneg (b-sheetSign t*z.2.val)]) hA)
  have hqx : a-sheetSign s'*z.1.val<a := (sq_lt_sq₀ hqx0 ha.le).mp
    (lt_of_le_of_lt (by nlinarith only [hq,sq_nonneg (b-sheetSign t'*z.2.val)]) hA)
  have hpy : b-sheetSign t*z.2.val<b := (sq_lt_sq₀ hpy0 hb.le).mp
    (lt_of_le_of_lt (by nlinarith only [hp,sq_nonneg (a-sheetSign s*z.1.val)]) hB)
  have hqy : b-sheetSign t'*z.2.val<b := (sq_lt_sq₀ hqy0 hb.le).mp
    (lt_of_le_of_lt (by nlinarith only [hq,sq_nonneg (a-sheetSign s'*z.1.val)]) hB)
  rcases different with hx|hy
  · have he : sheetSign s' = -sheetSign s := by
      cases s <;> cases s' <;> simp_all [sheetSign]
    rw [he] at hqx
    linarith only [hpx,hqx]
  · have he : sheetSign t' = -sheetSign t := by
      cases t <;> cases t' <;> simp_all [sheetSign]
    rw [he] at hqy
    linarith only [hpy,hqy]

#print axioms actual_corner_dist_sq_continuous
#print axioms actual_corner_coordinate_preserved
#print axioms actual_corner_placement_boundary_iff
#print axioms original_corner_patch_to_disk
#print axioms original_corner_strict_interior_is_open
#print axioms actual_distinct_rectangle_core_patches_disjoint
end SAQG.Full.Gravity.ProductScreen
