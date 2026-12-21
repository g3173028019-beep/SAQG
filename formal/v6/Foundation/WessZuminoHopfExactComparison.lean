import Foundation.WessZuminoExactFormCycle
import Foundation.WessZuminoSU2HopfChart

/-! The actual Hopf period box kills pullbacks of arbitrary exact
three-forms for the reasons needed in integer comparison: true
angular traces agree, and the radial faces genuinely lose one
tangent. The Hopf chart is not postulated to be a cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

noncomputable def wzHopfUpper : Space3 := ![Real.pi/2,2*Real.pi,2*Real.pi]

theorem wzHopfUpper_nonneg : (0 : Space3) ≤ wzHopfUpper := by
  intro i
  fin_cases i <;> norm_num [wzHopfUpper] <;> linarith [Real.pi_pos]

theorem wzHopf_periodic_face_phi :
    wzGenericBoxFace hopfSU2.field 1 (2*Real.pi) = wzGenericBoxFace hopfSU2.field 1 0 := by
  funext z
  simp only [wzGenericBoxFace,hopfSU2_phase_form]
  change embeddedSU2Block (circleMap 0 (Real.cos (z 0)) (2*Real.pi))
      (circleMap 0 (Real.sin (z 0)) (z 1)) =
    embeddedSU2Block (circleMap 0 (Real.cos (z 0)) 0)
      (circleMap 0 (Real.sin (z 0)) (z 1))
  have he := periodic_circleMap 0 (Real.cos (z 0)) 0
  rw [zero_add] at he
  rw [he]

theorem wzHopf_periodic_face_psi :
    wzGenericBoxFace hopfSU2.field 2 (2*Real.pi) = wzGenericBoxFace hopfSU2.field 2 0 := by
  funext z
  simp only [wzGenericBoxFace,hopfSU2_phase_form]
  change embeddedSU2Block (circleMap 0 (Real.cos (z 0)) (z 1))
      (circleMap 0 (Real.sin (z 0)) (2*Real.pi)) =
    embeddedSU2Block (circleMap 0 (Real.cos (z 0)) (z 1))
      (circleMap 0 (Real.sin (z 0)) 0)
  have he := periodic_circleMap 0 (Real.sin (z 0)) 0
  rw [zero_add] at he
  rw [he]

theorem wzHopf_radial_face_lower_zero (form : WZTwoFormOn Mat3) (z : Duffy2) :
    wzExactNaturalFaceDensity form (wzGenericBoxFace hopfSU2.field 0 0) z = 0 := by
  apply wzExactNaturalFaceDensity_zero_second
  · exact (wzGenericBoxFace_contDiff hopfSU2.field hopfSU2.smooth 0 0).differentiable (by decide)
  · intro t
    have he (y : Duffy2) : wzGenericBoxFace hopfSU2.field 0 0 y =
        embeddedSU2Block (circleMap 0 1 (y 0)) 0 := by
      simp only [wzGenericBoxFace,hopfSU2_phase_form]
      change embeddedSU2Block (circleMap 0 (Real.cos 0) (y 0))
        (circleMap 0 (Real.sin 0) (y 1)) = _
      simp [circleMap_zero_radius]
    simp [he]

theorem wzHopf_radial_face_upper_zero (form : WZTwoFormOn Mat3) (z : Duffy2) :
    wzExactNaturalFaceDensity form (wzGenericBoxFace hopfSU2.field 0 (Real.pi/2)) z = 0 := by
  let f := wzGenericBoxFace hopfSU2.field 0 (Real.pi/2)
  have hf := (wzGenericBoxFace_contDiff hopfSU2.field hopfSU2.smooth 0 (Real.pi/2)).differentiable (by decide)
  have he (y : Duffy2) : f y = embeddedSU2Block 0 (circleMap 0 1 (y 1)) := by
    simp only [f,wzGenericBoxFace,hopfSU2_phase_form]
    change embeddedSU2Block (circleMap 0 (Real.cos (Real.pi/2)) (y 0))
      (circleMap 0 (Real.sin (Real.pi/2)) (y 1)) = _
    simp [circleMap_zero_radius]
  let γ (s : ℝ) := z+s • (Pi.single 0 (1:ℝ) : Duffy2)
  have hγ : γ 0 = z := by simp [γ]
  have hd : HasDerivAt γ (Pi.single 0 (1:ℝ) : Duffy2) 0 := by
    simpa only [γ,id_eq,one_smul] using
      ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single 0 (1:ℝ) : Duffy2)).const_add z
  have ht := (hf (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [hγ] at ht
  have hc : (fun s => f (γ s)) = fun _ : ℝ => f z := by
    funext s
    simp [he,γ]
  have ht' : HasDerivAt (fun _ : ℝ => f z) (fderiv ℝ f z (Pi.single 0 1)) 0 := hc ▸ ht
  exact (form (f z)).map_coord_zero (i := 0) (ht'.unique (hasDerivAt_const 0 (f z)))

theorem wzHopf_exact_form_integral_zero (form : WZTwoFormOn Mat3) (hform : ContDiff ℝ 1 form) :
    (∫ x in Icc (0:Space3) wzHopfUpper, extDeriv form (hopfSU2.field x)
      (fun i => fderiv ℝ hopfSU2.field x (spaceBasis i))) = 0 := by
  rw [wzExactForm_box_pullback_stokes form hform hopfSU2.field hopfSU2.smooth
    (0:Space3) wzHopfUpper wzHopfUpper_nonneg]
  unfold wzExactFormBoundaryFlux
  rw [Fin.sum_univ_three]
  simp_rw [wzExactFace_is_oriented_pullback form hopfSU2.field hopfSU2.smooth]
  have e0 : wzHopfUpper 0 = Real.pi/2 := rfl
  have e1 : wzHopfUpper 1 = 2*Real.pi := rfl
  have e2 : wzHopfUpper 2 = 2*Real.pi := rfl
  simp [e0,e1,e2,wzHopf_radial_face_lower_zero,wzHopf_radial_face_upper_zero,
    wzHopf_periodic_face_phi,wzHopf_periodic_face_psi]

end SAQG.Foundation.WessZumino
