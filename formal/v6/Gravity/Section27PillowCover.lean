import Gravity.Section27QuietArea
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The exact topological flat cover of the actual doubled [-8,8]².
A circle coordinate ranges over each face width twice, so before unit
normalization the flat periods are 32, not 16. The smooth cap adjustment
is a separate operation; this module supplies the flat cover. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set Complex AddCircle Topology
noncomputable section
set_option maxHeartbeats 1000000

def pillowFold (z : Circle) : ℝ := 16/Real.pi*Real.arccos (z : ℂ).re-8

theorem pillow_fold_range (z : Circle) : pillowFold z∈Icc (-8:ℝ) 8 := by
  have H : 0≤16/Real.pi := by positivity
  have E : 16/Real.pi*Real.pi=16 := div_mul_cancel₀ _ Real.pi_ne_zero
  exact ⟨by unfold pillowFold; linarith [mul_nonneg H (Real.arccos_nonneg (z : ℂ).re)],
    by unfold pillowFold; linarith [mul_le_mul_of_nonneg_left (Real.arccos_le_pi (z : ℂ).re) H]⟩

theorem pillow_fold_continuous : Continuous pillowFold :=
  ((Real.continuous_arccos.comp (Complex.continuous_re.comp continuous_subtypeVal)).const_mul _).sub continuous_const

theorem pillow_fold_inversion (z : Circle) : pillowFold z⁻¹=pillowFold z := by
  rw [pillowFold,pillowFold,Circle.coe_inv_eq_conj,Complex.conj_re]

theorem pillow_fold_on_front_arc (t : ℝ) (H : t∈Icc (0:ℝ) (1/2)) :
    pillowFold (Circle.exp (2*Real.pi*t))=32*t-8 := by
  rw [pillowFold,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,
    Real.arccos_cos (by positivity [H.1]) (by nlinarith [Real.pi_pos,H.2])]
  field_simp [Real.pi_ne_zero]
  ring

private theorem pillow_fold_boundary_of_im_zero (z : Circle) (H : (z : ℂ).im=0) :
    |pillowFold z|=8 := by
  have N := Circle.normSq_coe z
  rw [Complex.normSq_apply,H,mul_zero,add_zero] at N
  have E : (z : ℂ).re^2=(1:ℝ)^2 := by rw [pow_two,N]; norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 E with Z|Z
  · simp [pillowFold,Z,Real.arccos_one]
  · rw [pillowFold,Z,Real.arccos_neg_one,div_mul_cancel₀ _ Real.pi_ne_zero]
    norm_num

def pillowBoxPoint (p : Circle×Circle) : Rect 8 8 :=
  (⟨pillowFold p.1,pillow_fold_range p.1⟩,⟨pillowFold p.2,pillow_fold_range p.2⟩)

def pillowFlatPair (p : Circle×Circle) : ℝ×ℝ := (pillowFold p.1,pillowFold p.2)

def pillowSideIndicator (p : Circle×Circle) : ℝ := (p.1:ℂ).im*(p.2:ℂ).im

def pillowFlatCircleCover (p : Circle×Circle) : FourCoreScreen :=
  if 0≤pillowSideIndicator p then concreteFlatSheet true (pillowFlatPair p)
  else concreteFlatSheet false (pillowFlatPair p)

theorem concrete_flat_at_box (s : Bool) (p : Rect 8 8) :
    concreteFlatSheet s (p.1.val,p.2.val)=Quotient.mk (rectangleSeam 8 8) (s,p) := by
  unfold concreteFlatSheet
  apply congrArg (Quotient.mk (rectangleSeam 8 8))
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Subtype.ext
      change max (-8) (min 8 p.1.val)=p.1.val
      rw [min_eq_right p.1.property.2,max_eq_right p.1.property.1]
    · apply Subtype.ext
      change max (-8) (min 8 p.2.val)=p.2.val
      rw [min_eq_right p.2.property.2,max_eq_right p.2.property.1]

theorem pillow_flat_face_seam (p : Circle×Circle) (H : pillowSideIndicator p=0) :
    concreteFlatSheet true (pillowFlatPair p)=concreteFlatSheet false (pillowFlatPair p) := by
  have E (s : Bool) : concreteFlatSheet s (pillowFlatPair p)=
      Quotient.mk (rectangleSeam 8 8) (s,pillowBoxPoint p) := concrete_flat_at_box s (pillowBoxPoint p)
  rw [E true,E false]
  apply Quotient.sound
  refine ⟨rfl,Or.inr ?_⟩
  have A := rect_radius_le_one (by norm_num : (0:ℝ)<8) (by norm_num : (0:ℝ)<8) (pillowBoxPoint p)
  apply le_antisymm A
  change 1≤max |pillowFold p.1/8| |pillowFold p.2/8|
  change (p.1:ℂ).im*(p.2:ℂ).im=0 at H
  rcases mul_eq_zero.mp H with Z|Z
  · have B : |pillowFold p.1/8|=1 := by
      rw [abs_div,abs_of_pos (show 0<(8:ℝ) by norm_num),pillow_fold_boundary_of_im_zero p.1 Z]
      norm_num
    rw [←B]
    exact le_max_left _ _
  · have B : |pillowFold p.2/8|=1 := by
      rw [abs_div,abs_of_pos (show 0<(8:ℝ) by norm_num),pillow_fold_boundary_of_im_zero p.2 Z]
      norm_num
    rw [←B]
    exact le_max_right _ _

theorem pillow_flat_circle_cover_continuous : Continuous pillowFlatCircleCover := by
  have A : Continuous pillowFlatPair :=
    (pillow_fold_continuous.comp continuous_fst).prodMk (pillow_fold_continuous.comp continuous_snd)
  have C : Continuous (fun z : Circle=>(z : ℂ).im) := Complex.continuous_im.comp continuous_subtypeVal
  have B : Continuous pillowSideIndicator := (C.comp continuous_fst).mul (C.comp continuous_snd)
  exact ((actual_concrete_flat_sheet_continuous true).comp A).if_le
    ((actual_concrete_flat_sheet_continuous false).comp A) continuous_const B
    (fun p H=>pillow_flat_face_seam p H.symm)

theorem pillow_flat_circle_cover_involution (p : Circle×Circle) :
    pillowFlatCircleCover (p.1⁻¹,p.2⁻¹)=pillowFlatCircleCover p := by
  have E : pillowFlatPair (p.1⁻¹,p.2⁻¹)=pillowFlatPair p := by
    simp [pillowFlatPair,pillow_fold_inversion]
  have H : pillowSideIndicator (p.1⁻¹,p.2⁻¹)=pillowSideIndicator p := by
    simp [pillowSideIndicator]
  rw [pillowFlatCircleCover,pillowFlatCircleCover,E,H]

/-- The normalized torus map, with actual attached geometric width
32 in either spatial direction before normalization. -/
def pillowFlatTorusCover (p : UnitAddTorus (Fin 2)) : FourCoreScreen :=
    pillowFlatCircleCover (AddCircle.toCircle (p 0),AddCircle.toCircle (p 1))

theorem pillow_flat_torus_cover_continuous : Continuous pillowFlatTorusCover := by
  have C : Continuous (@AddCircle.toCircle (1:ℝ)) := AddCircle.continuous_toCircle
  exact pillow_flat_circle_cover_continuous.comp
    ((C.comp (continuous_apply (0:Fin 2))).prodMk (C.comp (continuous_apply (1:Fin 2))))

theorem pillow_flat_torus_cover_involution (p : UnitAddTorus (Fin 2)) :
    pillowFlatTorusCover (-p)=pillowFlatTorusCover p := by
  unfold pillowFlatTorusCover
  rw [Pi.neg_apply,Pi.neg_apply,AddCircle.toCircle_neg,AddCircle.toCircle_neg]
  exact pillow_flat_circle_cover_involution (AddCircle.toCircle (p 0),AddCircle.toCircle (p 1))

#print axioms pillow_fold_on_front_arc
#print axioms pillow_flat_face_seam
#print axioms pillow_flat_circle_cover_continuous
#print axioms pillow_flat_circle_cover_involution
#print axioms pillow_flat_torus_cover_continuous
#print axioms pillow_flat_torus_cover_involution
end
end SAQG.Full.Gravity.ProductScreen
