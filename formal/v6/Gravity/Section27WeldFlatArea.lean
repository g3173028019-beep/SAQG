import Gravity.Section27WeldCapArea

/-! The actual flat-sheet contribution to the same old-coordinate weld
annulus. Registry signs and translation use the original rectangle
coordinates. The Jacobian gives the identical density on each branch,
with injectivity proved on the literal registered quadrant. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
open Set Topology MeasureTheory
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen

local instance weldFlatAreaBorelMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance weldFlatAreaBorelSpace : BorelSpace FourCoreScreen := ⟨rfl⟩

def registeredCornerAffine (v : Bool×Bool) (z : ℝ×ℝ) : ℝ×ℝ :=
  (8-sheetSign v.1*z.1,8-sheetSign v.2*z.2)

def concreteFlatToWeldOld (v : Bool×Bool) (side : Bool) (z : ℝ×ℝ) : ℝ×ℝ :=
  rawCornerSquare side (registeredCornerAffine v z)

def flatCornerAffineDerivative (v : Bool×Bool) : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-sheetSign v.1, 0; 0, -sheetSign v.2]).toContinuousLinearMap

def concreteFlatToWeldOldDerivative (v : Bool×Bool) (side : Bool) (z : ℝ×ℝ) :
    (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) :=
  (rawCornerSquareDerivative side (registeredCornerAffine v z)).comp (flatCornerAffineDerivative v)

theorem actual_registered_corner_affine_hasFDerivAt (v : Bool×Bool) (z : ℝ×ℝ) :
    HasFDerivAt (registeredCornerAffine v) (flatCornerAffineDerivative v) z := by
  unfold registeredCornerAffine flatCornerAffineDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hX : HasFDerivAt (Prod.fst : ℝ×ℝ→ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hY : HasFDerivAt (Prod.snd : ℝ×ℝ→ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have h := ((hX.const_mul (sheetSign v.1)).const_sub 8).prodMk
    ((hY.const_mul (sheetSign v.2)).const_sub 8)
  convert h using 1 <;> ext d <;> simp <;> ring_nf <;> simp

theorem actual_registered_corner_abs_deriv_det (v : Bool×Bool) :
    |(flatCornerAffineDerivative v).det|=1 := by
  unfold flatCornerAffineDerivative
  simp only [LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of,
    mul_zero,sub_zero,neg_mul_neg,abs_mul,sheet_sign_abs,one_mul]

theorem actual_concrete_flat_to_weld_old_hasFDerivAt (v : Bool×Bool) (s : Bool) (z : ℝ×ℝ) :
    HasFDerivAt (concreteFlatToWeldOld v s) (concreteFlatToWeldOldDerivative v s z) z :=
  (actual_raw_corner_square_hasFDerivAt s (registeredCornerAffine v z)).comp z
    (actual_registered_corner_affine_hasFDerivAt v z)

theorem actual_concrete_flat_to_weld_old_abs_det (v : Bool×Bool) (s : Bool) (z : ℝ×ℝ) :
    |(concreteFlatToWeldOldDerivative v s z).det|=4*cornerNormSq (registeredCornerAffine v z) := by
  change |LinearMap.det ((rawCornerSquareDerivative s (registeredCornerAffine v z)).toLinearMap.comp
    (flatCornerAffineDerivative v).toLinearMap)|=_
  rw [LinearMap.det_comp,abs_mul]
  change |(rawCornerSquareDerivative s (registeredCornerAffine v z)).det| *
    |(flatCornerAffineDerivative v).det|=_
  rw [actual_registered_corner_abs_deriv_det,actual_raw_corner_square_abs_det,mul_one]

theorem actual_concrete_flat_to_weld_old_area_factor (v : Bool×Bool) (s : Bool) (z : ℝ×ℝ)
    (hz : 0<cornerNormSq (registeredCornerAffine v z)) :
    |(concreteFlatToWeldOldDerivative v s z).det| * oldWeldChartWeight (concreteFlatToWeldOld v s z)=1 := by
  rw [actual_concrete_flat_to_weld_old_abs_det]
  simpa only [actual_raw_corner_square_abs_det,concreteFlatToWeldOld] using
    actual_flat_branch_area_weld_balance s (registeredCornerAffine v z) hz

theorem actual_raw_corner_square_injOn_positive_quadrant (s : Bool) :
    Set.InjOn (rawCornerSquare s) {q : ℝ×ℝ | 0≤q.1 ∧ 0≤q.2} := by
  intro x hx y hy hxy
  have hs : (cornerNormSq x)^2 = (cornerNormSq y)^2 := by
    simpa only [actual_raw_corner_normSq] using congrArg cornerNormSq hxy
  have he := (sq_eq_sq₀ (show 0≤cornerNormSq x from add_nonneg (sq_nonneg _) (sq_nonneg _))
      (show 0≤cornerNormSq y from add_nonneg (sq_nonneg _) (sq_nonneg _))).1 hs
  have hf : x.1^2-x.2^2=y.1^2-y.2^2 := congrArg Prod.fst hxy
  change x.1^2+x.2^2=y.1^2+y.2^2 at he
  exact Prod.ext ((sq_eq_sq₀ hx.1 hy.1).1 (by linarith only [he,hf]))
    ((sq_eq_sq₀ hx.2 hy.2).1 (by linarith only [he,hf]))

theorem actual_registered_corner_affine_inj (v : Bool×Bool) :
    Function.Injective (registeredCornerAffine v) := by
  rcases v with ⟨i,j⟩
  intro x y h
  have h₁ : 8-sheetSign i*x.1=8-sheetSign i*y.1 := congrArg Prod.fst h
  have h₂ : 8-sheetSign j*x.2=8-sheetSign j*y.2 := congrArg Prod.snd h
  apply Prod.ext
  · cases i <;> simp [sheetSign] at h₁ <;> linarith
  · cases j <;> simp [sheetSign] at h₂ <;> linarith

theorem actual_registered_inside_box_nonnegative (v : Bool×Bool) {z : ℝ×ℝ} (hz : z∈flatAreaBox) :
    0≤(registeredCornerAffine v z).1 ∧ 0≤(registeredCornerAffine v z).2 := by
  rcases v with ⟨i,j⟩
  have hx : z.1∈Icc (-8:ℝ) 8 := hz.1
  have hy : z.2∈Icc (-8:ℝ) 8 := hz.2
  constructor
  · cases i <;> simp [registeredCornerAffine,sheetSign] <;> linarith only [hx.1,hx.2]
  · cases j <;> simp [registeredCornerAffine,sheetSign] <;> linarith only [hy.1,hy.2]

theorem actual_concrete_flat_to_weld_old_injOn_box (v : Bool×Bool) (s : Bool) :
    Set.InjOn (concreteFlatToWeldOld v s) flatAreaBox := by
  intro x hx y hy h
  exact actual_registered_corner_affine_inj v
    (actual_raw_corner_square_injOn_positive_quadrant s
      (actual_registered_inside_box_nonnegative v hx)
      (actual_registered_inside_box_nonnegative v hy) h)

theorem native_flat_sheet_own_registered_rep (s : Bool) (z : Rect 8 8) :
    concreteFlatSheet s (z.1.val,z.2.val)=Quotient.mk (rectangleSeam 8 8) (s,z) := by
  unfold concreteFlatSheet
  apply Quotient.sound
  refine ⟨Prod.ext (Subtype.ext ?_) (Subtype.ext ?_),Or.inl rfl⟩
  · change max (-8:ℝ) (min 8 z.1.val)=z.1.val
    rw [min_eq_right z.1.property.2,max_eq_right z.1.property.1]
  · change max (-8:ℝ) (min 8 z.2.val)=z.2.val
    rw [min_eq_right z.2.property.2,max_eq_right z.2.property.1]

def FlatWeldNativeBand (v : Bool×Bool) (s : Bool) : Set (ℝ×ℝ) :=
  flatAreaExterior s ∩ concreteFlatSheet s ⁻¹' ActualWeldOpen v

theorem actual_flat_weld_native_band_measurable (v : Bool×Bool) (s : Bool) :
    MeasurableSet (FlatWeldNativeBand v s) :=
  (actual_flat_exterior_measurable s).inter
    ((actual_concrete_flat_sheet_continuous s).measurable
      (actual_weld_open_is_open v).measurableSet)

theorem actual_flat_weld_old_coords_eq_chart (v : Bool×Bool) (s : Bool) (z : ℝ×ℝ)
    (hz : z∈flatAreaBox) (hW : concreteFlatSheet s z∈ActualWeldOpen v) :
    (actual_weld_annulus_chart v ⟨concreteFlatSheet s z,hW⟩).val
      = concreteFlatToWeldOld v s z := by
  let Z : Rect 8 8 := (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩)
  have hRep : concreteFlatSheet s z=Quotient.mk (rectangleSeam 8 8) (s,Z) := by
    have he : (Z.1.val,Z.2.val)=z := rfl
    simpa only [he] using native_flat_sheet_own_registered_rep s Z
  have hZ : actual_corner_dist_sq 8 8 v.1 v.2
       (Quotient.mk (rectangleSeam 8 8) (s,Z))≤weldAnnulusUpper := by
    rw [←hRep]
    exact hW.2.le
  have he : intoExtendedCorner v ⟨concreteFlatSheet s z,hW⟩=
      ⟨Quotient.mk (rectangleSeam 8 8) (s,Z),hZ⟩ := Subtype.ext hRep
  change (extendedOldCornerChart v (intoExtendedCorner v ⟨concreteFlatSheet s z,hW⟩)).val=_
  rw [he]
  exact actual_old_corner_chart_on_sheet (by norm_num) (by norm_num) (sq_nonneg _)
    actual_weld_annulus_upper_fits_sheet.le actual_weld_annulus_upper_fits_sheet.le
    v.1 v.2 s Z hZ

theorem actual_registered_old_distance (v : Bool×Bool) (s : Bool) (z : ℝ×ℝ) (hz : z∈flatAreaBox) :
    actual_corner_dist_sq 8 8 v.1 v.2 (concreteFlatSheet s z)=
      cornerNormSq (registeredCornerAffine v z) := by
  let Z : Rect 8 8 := (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩)
  have hRep : concreteFlatSheet s z=Quotient.mk (rectangleSeam 8 8) (s,Z) := by
    have he : (Z.1.val,Z.2.val)=z := rfl
    simpa only [he] using native_flat_sheet_own_registered_rep s Z
  rw [hRep]
  rfl

def OldFlatWeldImage (v : Bool×Bool) (s : Bool) : Set (ℝ×ℝ) :=
  concreteFlatToWeldOld v s '' FlatWeldNativeBand v s

def OldFlatWeldArea (v : Bool×Bool) (s : Bool) : Measure (ℝ×ℝ) :=
  (volume.restrict (OldFlatWeldImage v s)).withDensity (fun Z=>ENNReal.ofReal (oldWeldChartWeight Z))

theorem actual_flat_weld_native_area_transports (v : Bool×Bool) (s : Bool) :
    Measure.map (concreteFlatToWeldOld v s) (volume.restrict (FlatWeldNativeBand v s)) =
      OldFlatWeldArea v s := by
  have hf : Continuous (concreteFlatToWeldOld v s) :=
    (continuous_iff_continuousAt.mpr (fun x=>
      (actual_concrete_flat_to_weld_old_hasFDerivAt v s x).continuousAt))
  have he := actual_chart_pushforward_withDensity_by_Jacobian (FlatWeldNativeBand v s)
    (actual_flat_weld_native_band_measurable v s) (concreteFlatToWeldOld v s) hf.measurable
    ((actual_concrete_flat_to_weld_old_injOn_box v s).mono (fun _ hx=>hx.1.1))
    (concreteFlatToWeldOldDerivative v s)
    (fun x _=>(actual_concrete_flat_to_weld_old_hasFDerivAt v s x).hasFDerivWithinAt)
    1 (fun Z=>ENNReal.ofReal (oldWeldChartWeight Z)) (fun x hx=>by
      have hPos : 0<cornerNormSq (registeredCornerAffine v x) := by
        have hh : resolvedCutoffSquare < actual_corner_dist_sq 8 8 v.1 v.2 (concreteFlatSheet s x) :=
          mem_iInter.mp hx.1.2 v
        rw [actual_registered_old_distance v s x hx.1.1] at hh
        exact lt_of_le_of_lt (sq_nonneg _) hh
      simp only [Pi.one_apply,←ENNReal.ofReal_mul (abs_nonneg _),
        actual_concrete_flat_to_weld_old_area_factor v s x hPos,ENNReal.ofReal_one])
  simpa only [withDensity_one,OldFlatWeldArea,OldFlatWeldImage] using he

theorem actual_flat_weld_preimage (v : Bool×Bool) (s : Bool) (B : Set (ℝ×ℝ)) :
    concreteFlatSheet s ⁻¹' actualWeldOldRegion v B ∩ flatAreaExterior s =
      concreteFlatToWeldOld v s ⁻¹' B ∩ FlatWeldNativeBand v s := by
  ext z
  constructor
  · rintro ⟨⟨p,hp,he⟩,hE⟩
    have hW : concreteFlatSheet s z∈ActualWeldOpen v := he ▸ p.property
    have hP : (⟨concreteFlatSheet s z,hW⟩ : ActualWeldOpen v)=p := Subtype.ext he.symm
    have hh := actual_flat_weld_old_coords_eq_chart v s z hE.1 hW
    rw [hP] at hh
    refine ⟨?_,hE,hW⟩
    change concreteFlatToWeldOld v s z∈B
    rw [←hh]
    exact hp
  · rintro ⟨hZ,hE,hW⟩
    let p : ActualWeldOpen v := ⟨concreteFlatSheet s z,hW⟩
    refine ⟨⟨p,?_,rfl⟩,hE⟩
    change (actual_weld_annulus_chart v p).val∈B
    rw [actual_flat_weld_old_coords_eq_chart v s z hE.1 hW]
    exact hZ

theorem actual_quiet_flat_contribution_in_old_weld_chart (v : Bool×Bool) (s : Bool)
    {B : Set (ℝ×ℝ)} (hB : MeasurableSet B) :
    concreteFlatQuietArea s (actualWeldOldRegion v B)=OldFlatWeldArea v s B := by
  have hR := actual_weld_old_region_measurable v hB
  have hf := (actual_concrete_flat_sheet_continuous s).measurable
  have hw : Measurable (concreteFlatToWeldOld v s) :=
    (continuous_iff_continuousAt.mpr (fun x=>
      (actual_concrete_flat_to_weld_old_hasFDerivAt v s x).continuousAt)).measurable
  rw [concreteFlatQuietArea,Measure.map_apply hf hR,Measure.restrict_apply (hf hR),
    actual_flat_weld_preimage v s B,←actual_flat_weld_native_area_transports v s,
    Measure.map_apply hw hB,Measure.restrict_apply (hw hB)]

#print axioms actual_concrete_flat_to_weld_old_hasFDerivAt
#print axioms actual_concrete_flat_to_weld_old_area_factor
#print axioms actual_flat_weld_old_coords_eq_chart
#print axioms actual_flat_weld_native_area_transports
#print axioms actual_quiet_flat_contribution_in_old_weld_chart
end SAQG.Full.Gravity.ProductScreen
