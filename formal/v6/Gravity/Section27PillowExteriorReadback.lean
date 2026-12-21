import Gravity.Section27PillowFourierInput
import Gravity.Section27PillowPhysicalCover
import Gravity.Section27PillowPeriodicRHS
import Gravity.Section27QuietEdgeChart
import Gravity.Section27TorusPeriodicDeriv

/-! Exact physical flat-face lift and forcing normalization. This
supplies affine normalized coordinates for the native face rather
than a model with independently chosen sheet signs. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Function Complex
open SAQG.Full.Gravity.ProductScreen.EdgeChart
noncomputable section
set_option maxHeartbeats 1100000
local instance pillowExteriorRHSMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen

private theorem allShift (x : ℝ) :
    pillowAxialDistance (x-1/2)=16-pillowAxialDistance x := by
  unfold pillowAxialDistance pillowFold
  have A : (16:ℝ)/Real.pi*Real.pi=16 := div_mul_cancel₀ _ Real.pi_ne_zero
  rw [show 2*Real.pi*(x-1/2)=2*Real.pi*x-Real.pi by ring,
    Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Real.cos_sub_pi,Real.arccos_neg]
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  linarith

private theorem differsFromCentre (s : Bool) (x : ℝ) :
    pillowAxialDistance (x-pillowCornerCentreCoord s)=
      8-sheetSign s*pillowFold (Circle.exp (2*Real.pi*x)) := by
  cases s
  · simp [pillowCornerCentreCoord,pillowAxialDistance,sheetSign]
  · simp only [pillowCornerCentreCoord,ite_true]
    rw [allShift,pillowAxialDistance]
    simp [sheetSign]
    ring

private theorem atOriginalBox (p : Circle×Circle) :
    pillowFlatCircleCover p=Quotient.mk (rectangleSeam 8 8)
      ((if 0≤pillowSideIndicator p then true else false),pillowBoxPoint p) := by
  unfold pillowFlatCircleCover
  split_ifs
  · exact concrete_flat_at_box true (pillowBoxPoint p)
  · exact concrete_flat_at_box false (pillowBoxPoint p)

private theorem flatCircleRead (x : Plane) :
    pillowFlatTorusCover (wrap x) =
      pillowFlatCircleCover (Circle.exp (2*Real.pi*(x 0)),Circle.exp (2*Real.pi*(x 1))) := by
  unfold pillowFlatTorusCover wrap
  simp only [AddCircle.toCircle_apply_mk,div_one]

theorem actual_pillow_flat_old_corner_dist_from_plane (w : Bool×Bool) (x : Plane) :
    pillowCornerDistSq w (x 0,x 1)=
      actual_corner_dist_sq 8 8 w.1 w.2 (pillowFlatTorusCover (wrap x)) := by
  rw [flatCircleRead,atOriginalBox]
  change (pillowAxialDistance (x 0-pillowCornerCentreCoord w.1))^2+
    (pillowAxialDistance (x 1-pillowCornerCentreCoord w.2))^2 =
    (8-sheetSign w.1*pillowFold (Circle.exp (2*Real.pi*(x 0))))^2+
    (8-sheetSign w.2*pillowFold (Circle.exp (2*Real.pi*(x 1))))^2
  rw [differsFromCentre,differsFromCentre]

def pillowFacePlane (s : Bool) (z : ℝ×ℝ) : Plane :=
  ![(z.1+8)/32,sheetSign s*((z.2+8)/32)]

private theorem faceSign (u : ℝ) (U : 0≤u) (V : u≤1/2) :
    0≤(Circle.exp (2*Real.pi*u):ℂ).im := by
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr V)])

theorem actual_pillow_flat_face_affine_readback (s : Bool) (z : ℝ×ℝ)
    (A : z.1∈Icc (-8:ℝ) 8) (B : z.2∈Icc (-8:ℝ) 8) :
    pillowFlatTorusCover (wrap (pillowFacePlane s z))=concreteFlatSheet s z := by
  let x := (z.1+8)/32
  let y := (z.2+8)/32
  have X : x∈Icc (0:ℝ) (1/2) := ⟨by dsimp [x]; linarith [A.1],by dsimp [x]; linarith [A.2]⟩
  have Y : y∈Icc (0:ℝ) (1/2) := ⟨by dsimp [y]; linarith [B.1],by dsimp [y]; linarith [B.2]⟩
  let p := Circle.exp (2*Real.pi*x)
  let q := Circle.exp (2*Real.pi*y)
  have P : pillowFold p=z.1 := by
    rw [pillow_fold_on_front_arc _ X]
    unfold x
    ring
  have Q : pillowFold q=z.2 := by
    rw [pillow_fold_on_front_arc _ Y]
    unfold y
    ring
  have T := mul_nonneg (faceSign _ X.1 X.2) (faceSign _ Y.1 Y.2)
  have V : pillowSideIndicator (p,q)≥0 := T
  have G : pillowFlatPair (p,q)=z := Prod.ext P Q
  rw [flatCircleRead]
  cases s
  · have E : (Circle.exp (2*Real.pi*((pillowFacePlane false z) 0)),
        Circle.exp (2*Real.pi*((pillowFacePlane false z) 1)))=(p,q⁻¹) := by
      apply Prod.ext
      · rfl
      · change Circle.exp (2*Real.pi*(sheetSign false*y))=q⁻¹
        unfold q
        rw [show 2*Real.pi*(sheetSign false*y)= -(2*Real.pi*y) by simp [sheetSign,mul_neg],
          Circle.exp_neg]
    rw [E]
    have R : pillowFlatPair (p,q⁻¹)=z :=
      Prod.ext P ((pillow_fold_inversion q).trans Q)
    have S : pillowSideIndicator (p,q⁻¹)= -pillowSideIndicator (p,q) := by
      simp [pillowSideIndicator]
    by_cases K : pillowSideIndicator (p,q)=0
    · have N : pillowSideIndicator (p,q⁻¹)=0 := by rw [S,K,neg_zero]
      rw [pillowFlatCircleCover,ite_eq_left (by rw [N]),pillow_flat_face_seam _ N,R]
    · have D : ¬0≤pillowSideIndicator (p,q⁻¹) := by
        rw [S]
        exact not_le.mpr (neg_neg_of_pos (lt_of_le_of_ne V (Ne.symm K)))
      rw [pillowFlatCircleCover,ite_eq_right D,R]
  · have E : (Circle.exp (2*Real.pi*((pillowFacePlane true z) 0)),
        Circle.exp (2*Real.pi*((pillowFacePlane true z) 1)))=(p,q) := by
      apply Prod.ext
      · rfl
      · change Circle.exp (2*Real.pi*(sheetSign true*y))=q
        simp [q,sheetSign]
    rw [E,pillowFlatCircleCover,ite_eq_left V,G]

private theorem cutoffOuter3 : (concreteWeldRadius 3)^2≤resolvedCutoffSquare := by
  have N := concreteWeldRadius_increasing.monotone (show (0:ℝ)≤3 by norm_num)
  rw [concreteWeldRadius_interior 0 (by norm_num)] at N
  exact pow_le_pow_left₀ N (concreteWeldRadius_increasing.monotone (by norm_num)) 2

def pillowOuterCollar : Set FourCoreScreen :=
  {p | ∀ w : Bool×Bool, (concreteWeldRadius 3)^2<actual_corner_dist_sq 8 8 w.1 w.2 p}

theorem pillow_outer_collar_open : IsOpen pillowOuterCollar := by
  have E : pillowOuterCollar = ⋂ w : Bool×Bool,
      {p : FourCoreScreen | (concreteWeldRadius 3)^2<actual_corner_dist_sq 8 8 w.1 w.2 p} := by
    ext p
    unfold pillowOuterCollar
    simp only [mem_ofPred_eq,mem_iInter]
  rw [E]
  exact isOpen_iInter_of_finite (fun w=>isOpen_lt continuous_const
    (actual_corner_dist_sq_continuous 8 8 w.1 w.2))

theorem actual_pillow_exterior_in_outer_collar : quietExterior ⊆ pillowOuterCollar := by
  intro p E w
  exact cutoffOuter3.trans_lt (mem_iInter.mp E w)

theorem actual_pillow_collar_unchanged_physical (x : Plane)
    (E : pillowFlatTorusCover (wrap x)∈pillowOuterCollar) :
    actualPillowPhysicalCover (wrap x)=pillowFlatTorusCover (wrap x) := by
  apply actual_pillow_four_cap_homeomorph_identity_outer
  intro w
  exact (E w).le

theorem actual_pillow_exterior_unchanged_physical (x : Plane)
    (E : pillowFlatTorusCover (wrap x)∈quietExterior) :
    actualPillowPhysicalCover (wrap x)=pillowFlatTorusCover (wrap x) :=
  actual_pillow_collar_unchanged_physical x (actual_pillow_exterior_in_outer_collar E)

theorem actual_annular_fourier_collar_exact (F : ℝ) (v : Bool×Bool) (t : ℝ) (x : Plane)
    (E : pillowFlatTorusCover (wrap x)∈pillowOuterCollar) :
    originalAnnularFourierSource F v t x=
      quietMean actualFourCoreQuietArea (concreteAnnularPulse F v t)/F := by
  let z := (x 0,x 1)
  have A (w : Bool×Bool) : (concreteWeldRadius 3)^2≤pillowCornerDistSq w z := by
    change (concreteWeldRadius 3)^2≤pillowCornerDistSq w (x 0,x 1)
    rw [actual_pillow_flat_old_corner_dist_from_plane]
    exact (E w).le
  have G : actualPillowGlobalWeight z=1 := by
    unfold actualPillowGlobalWeight
    have R : ∑ w : Bool×Bool, actualPillowWeightCorrection (pillowCornerDistSq w z)=0 := by
      refine Finset.sum_eq_zero fun w _=>?_
      unfold actualPillowWeightCorrection
      rw [(actual_pillow_cap_weight_and_label_match_flat _ (A w)).1,sub_self]
    rw [R,add_zero]
  have S : actualPillowGlobalAnnularShape v z=0 := by
    unfold actualPillowGlobalAnnularShape actualPillowAnnularWeighted
    rw [(actual_pillow_cap_weight_and_label_match_flat _ (A v)).2]
    have T : 1≤pillowCornerDistSq v z := by
      have K := concreteWeldRadius_increasing.monotone (show (1:ℝ)≤3 by norm_num)
      rw [concreteWeldRadius_interior _ le_rfl] at K
      exact (show (1:ℝ)≤(concreteWeldRadius 3)^2 by nlinarith).trans (A v)
    rw [actual_annular_cutoff_zero_inner_or_outer (Or.inr T),mul_zero]
  change actualPillowLiftedAnnularRHS F v t z=_
  unfold actualPillowLiftedAnnularRHS
  rw [G,S,mul_zero,mul_one,zero_sub,neg_neg]

theorem actual_annular_fourier_exterior_exact (F : ℝ) (v : Bool×Bool) (t : ℝ) (x : Plane)
    (E : pillowFlatTorusCover (wrap x)∈quietExterior) :
    originalAnnularFourierSource F v t x=
      quietMean actualFourCoreQuietArea (concreteAnnularPulse F v t)/F :=
  actual_annular_fourier_collar_exact F v t x (actual_pillow_exterior_in_outer_collar E)

theorem actual_pillow_physical_face_affine_outer (s : Bool) (z : ℝ×ℝ)
    (A : z.1∈Icc (-8:ℝ) 8) (B : z.2∈Icc (-8:ℝ) 8)
    (E : concreteFlatSheet s z∈pillowOuterCollar) :
    actualPillowPhysicalCover (wrap (pillowFacePlane s z))=concreteFlatSheet s z := by
  have H := actual_pillow_flat_face_affine_readback s z A B
  rw [actual_pillow_collar_unchanged_physical _ (H.symm ▸ E),H]

theorem actual_pillow_physical_face_affine_readback (s : Bool) (z : ℝ×ℝ)
    (A : z.1∈Icc (-8:ℝ) 8) (B : z.2∈Icc (-8:ℝ) 8)
    (E : concreteFlatSheet s z∈quietExterior) :
    actualPillowPhysicalCover (wrap (pillowFacePlane s z))=concreteFlatSheet s z := by
  have H := actual_pillow_flat_face_affine_readback s z A B
  rw [actual_pillow_exterior_unchanged_physical _ (H.symm ▸ E),H]

#print axioms actual_pillow_flat_old_corner_dist_from_plane
#print axioms actual_pillow_flat_face_affine_readback
#print axioms pillow_outer_collar_open
#print axioms actual_pillow_exterior_unchanged_physical
#print axioms actual_annular_fourier_collar_exact
#print axioms actual_annular_fourier_exterior_exact
#print axioms actual_pillow_physical_face_affine_readback
end
end SAQG.Full.Gravity.ProductScreen

