import Gravity.Section27PillowRawCorner
import Gravity.Section27PillowCapGerms

/-! Signed square on the true torus-to-cap overlap. The corner
reflection is fixed by the original two face signs and is not an
assumed global orientation. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Complex AddCircle Function Set
noncomputable section
set_option maxHeartbeats 1250000

def pillowCornerParity (w : Bool×Bool) : ℝ :=
  sheetSign (!w.1)*sheetSign (!w.2)

def pillowLocalPlane (w : Bool×Bool) (x y : ℝ) : Plane :=
  ![pillowCornerCentreCoord w.1+x/32,pillowCornerCentreCoord w.2+y/32]

private def nearCircle (s : Bool) (u : ℝ) : Circle :=
  Circle.exp (2*Real.pi*(pillowCornerCentreCoord s+u/32))

private def nearPair (w : Bool×Bool) (x y : ℝ) : Circle×Circle :=
  (nearCircle w.1 x,nearCircle w.2 y)

private theorem foldNear (s : Bool) (u : ℝ) (U : |u|<16) :
    pillowFold (nearCircle s u)=sheetSign s*(8-|u|) := by
  have R : |u/32|≤(1/2:ℝ) := by rw [abs_div]; norm_num; linarith
  have D := pillow_axial_distance_near_origin (u/32) R
  unfold pillowAxialDistance at D
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<32)] at D
  cases s
  · simp only [nearCircle,pillowCornerCentreCoord,Bool.false_eq_true,ite_false,zero_add,sheetSign]
    linarith
  · simp only [nearCircle,pillowCornerCentreCoord,ite_true,sheetSign,one_mul]
    unfold pillowFold at D ⊢
    rw [show 2*Real.pi*((1/2:ℝ)+u/32)=2*Real.pi*(u/32)+Real.pi by ring,
      Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Real.cos_add_pi,Real.arccos_neg]
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re] at D
    have C : (16:ℝ)/Real.pi*Real.pi=16 := div_mul_cancel₀ _ Real.pi_ne_zero
    linarith

private def sineFactor (u : ℝ) : ℝ :=
  if u=0 then 1 else Real.sin (2*Real.pi*(u/32))/u

private theorem sineFactor_pos (u : ℝ) (U : |u|<16) : 0<sineFactor u := by
  unfold sineFactor
  by_cases Z : u=0
  · rw [ite_eq_left Z]; norm_num
  · rw [ite_eq_right Z]
    have E := abs_lt.mp U
    rcases lt_or_gt_of_ne Z with T|T
    · apply div_pos_of_neg_of_neg _ T
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [mul_neg_of_pos_of_neg Real.pi_pos T])
        (by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr (show -16<u from E.1))])
    · apply div_pos _ T
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr (show u<16 from E.2))])

private theorem imNear (s : Bool) (u : ℝ) :
    (nearCircle s u : ℂ).im=sheetSign (!s)*u*sineFactor u := by
  have E : u*sineFactor u=Real.sin (2*Real.pi*(u/32)) := by
    by_cases Z : u=0
    · simp [Z]
    · rw [sineFactor,ite_eq_right Z]
      field_simp [Z]
  rw [mul_assoc,E,nearCircle,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  cases s
  · simp [pillowCornerCentreCoord,sheetSign]
  · simp only [pillowCornerCentreCoord,ite_true,Bool.not_true,sheetSign,Bool.false_eq_true,
      ite_false,neg_mul,one_mul]
    rw [show 2*Real.pi*((1/2:ℝ)+u/32)=2*Real.pi*(u/32)+Real.pi by ring,
      Real.sin_add_pi]

private theorem sameNearWrap (w : Bool×Bool) (x y : ℝ) :
    pillowFlatTorusCover (wrap (pillowLocalPlane w x y))=pillowFlatCircleCover (nearPair w x y) := by
  unfold pillowFlatTorusCover
  have E (u : ℝ) : AddCircle.toCircle (u : UnitAddCircle)=Circle.exp (2*Real.pi*u) := by
    rw [AddCircle.toCircle_apply_mk,div_one]
  change pillowFlatCircleCover
    (AddCircle.toCircle ((pillowCornerCentreCoord w.1+x/32 : ℝ) : UnitAddCircle),
    AddCircle.toCircle ((pillowCornerCentreCoord w.2+y/32 : ℝ) : UnitAddCircle))=_
  rw [E,E]
  rfl

private def nearSheet (w : Bool×Bool) (x y : ℝ) : Bool :=
  if 0≤pillowSideIndicator (nearPair w x y) then true else false

private theorem nearRep (w : Bool×Bool) (x y : ℝ) :
    pillowFlatTorusCover (wrap (pillowLocalPlane w x y))=
      Quotient.mk (rectangleSeam 8 8) (nearSheet w x y,pillowBoxPoint (nearPair w x y)) := by
  rw [sameNearWrap]
  unfold pillowFlatCircleCover nearSheet
  split_ifs
  · exact concrete_flat_at_box true (pillowBoxPoint (nearPair w x y))
  · exact concrete_flat_at_box false (pillowBoxPoint (nearPair w x y))

private theorem nearDeltas (w : Bool×Bool) (x y : ℝ) (X : |x|<16) (Y : |y|<16) :
    rectangleToCorner w.1 w.2 (pillowBoxPoint (nearPair w x y))=(|x|,|y|) := by
  change (8-sheetSign w.1*pillowFold (nearCircle w.1 x),
    8-sheetSign w.2*pillowFold (nearCircle w.2 y))=_
  rw [foldNear _ _ X,foldNear _ _ Y]
  rcases w with ⟨a,b⟩
  cases a <;> cases b <;> simp [sheetSign]

private theorem nearSignedY (w : Bool×Bool) (x y : ℝ) (X : |x|<16) (Y : |y|<16) :
    sheetSign (nearSheet w x y)*(2*|x| * |y|)=2*x*(pillowCornerParity w*y) := by
  have F : pillowSideIndicator (nearPair w x y)=
      (pillowCornerParity w*x*y)*(sineFactor x*sineFactor y) := by
    change (nearCircle w.1 x : ℂ).im*(nearCircle w.2 y : ℂ).im=_
    rw [imNear,imNear]
    unfold pillowCornerParity
    ring
  have P : |pillowCornerParity w|=1 := by
    unfold pillowCornerParity
    rw [abs_mul,sheet_sign_abs,sheet_sign_abs,one_mul]
  have A : |pillowCornerParity w*x*y|=|x| * |y| := by rw [abs_mul,abs_mul,P,one_mul]
  have I : 0≤pillowSideIndicator (nearPair w x y) ↔ 0≤pillowCornerParity w*x*y := by
    rw [F,mul_nonneg_iff_of_pos_right (mul_pos (sineFactor_pos x X) (sineFactor_pos y Y))]
  have L : 2 * |x| * |y|=2*(|x| * |y|) := by ring
  have R : 2*x*(pillowCornerParity w*y)=2*(pillowCornerParity w*x*y) := by ring
  unfold nearSheet
  rw [L,R,←A]
  by_cases H : 0≤pillowCornerParity w*x*y
  · simp [ite_eq_left (I.2 H),sheetSign,abs_of_nonneg H]
  · have N : pillowCornerParity w*x*y≤0 := le_of_not_ge H
    simp [ite_eq_right (fun T=>H (I.1 T)),sheetSign,abs_of_nonpos N]

theorem actual_pillow_near_old_quarters (w : Bool×Bool) (x y : ℝ) (X : |x|<16) (Y : |y|<16) :
    actual_corner_dist_sq 8 8 w.1 w.2
      (pillowFlatTorusCover (wrap (pillowLocalPlane w x y)))=x^2+y^2 := by
  rw [nearRep]
  change cornerNormSq (rectangleToCorner w.1 w.2 (pillowBoxPoint (nearPair w x y)))=_
  rw [nearDeltas w x y X Y]
  simp [cornerNormSq,sq_abs]

theorem actual_pillow_near_branch_physical_square (w : Bool×Bool) (x y : ℝ)
    (X : |x|<16) (Y : |y|<16) (B : x^2+y^2≤resolvedCutoffSquare) :
    ∃ q : ResolvedCornerPatch w.1 w.2,
      q.val=actualPillowPhysicalCover (wrap (pillowLocalPlane w x y)) ∧
      isothermalCapChart (((actual_four_core_screen_chart w.1 w.2) q).val)=
        cornerScale isoWeldScale (unfoldedCornerSquare (x,pillowCornerParity w*y)) := by
  let t := wrap (pillowLocalPlane w x y)
  have T : actual_corner_dist_sq 8 8 w.1 w.2 (pillowFlatTorusCover t)≤resolvedCutoffSquare := by
    rw [actual_pillow_near_old_quarters w x y X Y]
    exact B
  obtain ⟨q,Q,E⟩ := actual_pillow_physical_cover_cap_readback w t T
  refine ⟨q,Q,?_⟩
  rw [E,actual_pillow_cap_reparam_chart_eq]
  congr 1
  have V : cornerNormSq (rectangleToCorner w.1 w.2 (pillowBoxPoint (nearPair w x y)))≤
      resolvedCutoffSquare := by
    rw [nearDeltas w x y X Y]
    simpa [cornerNormSq,sq_abs] using B
  have R := actual_registered_old_chart_raw_corner w (nearSheet w x y) (pillowBoxPoint (nearPair w x y)) V
  have H : (⟨pillowFlatTorusCover t,T⟩ : ResolvedCornerPatch w.1 w.2)=
      ⟨Quotient.mk (rectangleSeam 8 8) (nearSheet w x y,pillowBoxPoint (nearPair w x y)),V⟩ :=
    Subtype.ext (nearRep w x y)
  rw [H,R,nearDeltas w x y X Y]
  apply Prod.ext
  · simp [rawCornerSquare,unfoldedCornerSquare,sq_abs,show pillowCornerParity w^2=1 by
      rcases w with ⟨a,b⟩; cases a <;> cases b <;> norm_num [pillowCornerParity,sheetSign],mul_pow]
  · exact nearSignedY w x y X Y

/-- Local integration lemma for §27. The whole open collar, including
the cutoff circle, uses the same signed square and the physical cover. -/
theorem actual_pillow_signed_square_on_whole_weld (w : Bool×Bool) (x y : ℝ)
    (X : |x|<16) (Y : |y|<16) (B : x^2+y^2 ∈ Ioo weldAnnulusLower weldAnnulusUpper) :
    ∃ q : OldWeldAnnulus,
      q.val = unfoldedCornerSquare (x,pillowCornerParity w*y) ∧
      ((actual_weld_annulus_chart w).symm q).val =
        actualPillowPhysicalCover (wrap (pillowLocalPlane w x y)) := by
  let t := wrap (pillowLocalPlane w x y)
  have D : pillowFlatTorusCover t ∈ ActualWeldOpen w := by
    change actual_corner_dist_sq 8 8 w.1 w.2
      (pillowFlatTorusCover (wrap (pillowLocalPlane w x y))) ∈ Ioo _ _
    rw [actual_pillow_near_old_quarters w x y X Y]
    exact B
  let p : ActualWeldOpen w := ⟨pillowFlatTorusCover t,D⟩
  refine ⟨actual_weld_annulus_chart w p,?_,?_⟩
  · let s := nearSheet w x y
    let z := pillowBoxPoint (nearPair w x y)
    have A : actual_corner_dist_sq 8 8 w.1 w.2
        (Quotient.mk (rectangleSeam 8 8) (s,z)) ≤ weldAnnulusUpper := by
      rw [← nearRep w x y]
      exact D.2.le
    have E : intoExtendedCorner w p =
        ⟨Quotient.mk (rectangleSeam 8 8) (s,z), A⟩ := Subtype.ext (nearRep w x y)
    change (extendedOldCornerChart w (intoExtendedCorner w p)).val = _
    rw [E]
    unfold extendedOldCornerChart
    refine Eq.trans (actual_old_corner_chart_on_sheet (a:=8) (b:=8) (R:=weldAnnulusUpper)
      (by norm_num) (by norm_num) (sq_nonneg _)
      actual_weld_annulus_upper_fits_sheet.le actual_weld_annulus_upper_fits_sheet.le
      w.1 w.2 s z A) ?_
    unfold z s
    rw [nearDeltas w x y X Y]
    apply Prod.ext
    · simp [rawCornerSquare,unfoldedCornerSquare,sq_abs,show pillowCornerParity w^2=1 by
        rcases w with ⟨a,b⟩; cases a <;> cases b <;> norm_num [pillowCornerParity,sheetSign],mul_pow]
    · exact nearSignedY w x y X Y
  · rw [Homeomorph.symm_apply_apply]
    symm
    apply actual_pillow_four_cap_homeomorph_identity_outer
    intro j
    by_cases e : j=w
    · subst j
      exact D.1.le
    · have ne : j.1≠w.1 ∨ j.2≠w.2 := by
        by_contra! h
        exact e (Prod.ext h.1 h.2)
      have dis := actual_distinct_rectangle_core_patches_disjoint (a:=8) (b:=8)
        (R:=weldAnnulusUpper) (by norm_num) (by norm_num)
        actual_weld_annulus_upper_fits_sheet actual_weld_annulus_upper_fits_sheet
        j.1 j.2 w.1 w.2 ne
      have far : weldAnnulusUpper < actual_corner_dist_sq 8 8 j.1 j.2 (pillowFlatTorusCover t) :=
        lt_of_not_ge (fun r => Set.disjoint_left.mp dis r D.2.le)
      exact (actual_cutoff_strictly_in_weld_annulus.1.trans
        actual_cutoff_strictly_in_weld_annulus.2).le.trans far.le

#print axioms actual_pillow_signed_square_on_whole_weld


#print axioms actual_pillow_near_old_quarters
#print axioms actual_pillow_near_branch_physical_square
end
end SAQG.Full.Gravity.ProductScreen

