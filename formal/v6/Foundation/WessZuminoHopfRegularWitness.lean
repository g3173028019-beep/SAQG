import Foundation.WessZuminoSU2ChartCartan
import Foundation.WessZuminoSU2Outward

/-! An actual single regular chart preimage in the Hopf comparison
box. The derivative is proved nonsingular from the existing checked
outward-frame determinant and the true chart inverse; the parameter
faces cannot create another preimage. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

noncomputable def wzHopfWitness : Space3 := ![Real.pi/4,Real.pi,Real.pi]

theorem wzHopfWitness_open : wzHopfWitness ∈ hopfOpenBox := by
  change (Real.pi/4 ∈ Ioo 0 (Real.pi/2)) ∧ (Real.pi ∈ Ioo 0 (2*Real.pi)) ∧
    (Real.pi ∈ Ioo 0 (2*Real.pi))
  exact ⟨⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩,
    ⟨Real.pi_pos,by linarith [Real.pi_pos]⟩,⟨Real.pi_pos,by linarith [Real.pi_pos]⟩⟩

theorem wzHopfWitness_first_re_negative :
    (hopfSU2.field wzHopfWitness 0 0).re < 0 := by
  rw [hopfSU2_phase_form]
  change (circleMap 0 (Real.cos (Real.pi/4)) Real.pi).re < 0
  rw [circleMap_zero_re,Real.cos_pi,mul_neg,mul_one]
  exact neg_neg_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)

theorem wzHopfWitness_second_re_negative :
    (hopfSU2.field wzHopfWitness 0 1).re < 0 := by
  rw [hopfSU2_phase_form]
  change (circleMap 0 (Real.sin (Real.pi/4)) Real.pi).re < 0
  rw [circleMap_zero_re,Real.cos_pi,mul_neg,mul_one]
  exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))

theorem wzHopfWitness_chart : wzHopfWitness ∈ su2RegularChartDomain hopfSU2 := by
  change su3Latitude (su2StereoLift (hopfSU2.field wzHopfWitness)) ≠ 1
  change (hopfSU2.field wzHopfWitness 0 0).re ≠ 1
  exact ne_of_lt (wzHopfWitness_first_re_negative.trans zero_lt_one)

theorem wzHopfWitness_unique_in_closed (x : Space3) (hx : x ∈ hopfClosedBox)
    (he : hopfSU2.field x = hopfSU2.field wzHopfWitness) : x = wzHopfWitness := by
  have hz := congrArg (fun U : Mat3 => (U 0 0).re) he
  have hw := congrArg (fun U : Mat3 => (U 0 1).re) he
  have hz' : Real.cos (x 0)*Real.cos (x 1) < 0 := by
    have hh := wzHopfWitness_first_re_negative
    rw [← hz,hopfSU2_phase_form] at hh
    change (circleMap 0 (Real.cos (x 0)) (x 1)).re < 0 at hh
    simpa only [circleMap_zero_re] using hh
  have hw' : Real.sin (x 0)*Real.cos (x 2) < 0 := by
    have hh := wzHopfWitness_second_re_negative
    rw [← hw,hopfSU2_phase_form] at hh
    change (circleMap 0 (Real.sin (x 0)) (x 2)).re < 0 at hh
    simpa only [circleMap_zero_re] using hh
  have hcos : 0 ≤ Real.cos (x 0) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1.1,Real.pi_pos],hx.1.2⟩
  have hsin : 0 ≤ Real.sin (x 0) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx.1.1 (hx.1.2.trans (by linarith [Real.pi_pos]))
  have ht0 : x 0 ≠ 0 := by intro h; simp [h] at hw'
  have ht1 : x 0 ≠ Real.pi/2 := by intro h; simp [h] at hz'
  have hφ0 : x 1 ≠ 0 := by intro h; simp [h,not_lt_of_ge hcos] at hz'
  have hφ1 : x 1 ≠ 2*Real.pi := by intro h; simp [h,Real.cos_two_pi,not_lt_of_ge hcos] at hz'
  have hψ0 : x 2 ≠ 0 := by intro h; simp [h,not_lt_of_ge hsin] at hw'
  have hψ1 : x 2 ≠ 2*Real.pi := by intro h; simp [h,Real.cos_two_pi,not_lt_of_ge hsin] at hw'
  exact hopfSU2_unique_on_openBox
    ⟨⟨lt_of_le_of_ne hx.1.1 ht0.symm,lt_of_le_of_ne hx.1.2 ht1⟩,
      ⟨lt_of_le_of_ne hx.2.1.1 hφ0.symm,lt_of_le_of_ne hx.2.1.2 hφ1⟩,
      ⟨lt_of_le_of_ne hx.2.2.1 hψ0.symm,lt_of_le_of_ne hx.2.2.2 hψ1⟩⟩ wzHopfWitness_open he

theorem wzHopfWitness_regular :
    (fderiv ℝ (su2RegularChartMap hopfSU2) wzHopfWitness).det ≠ 0 := by
  let x := wzHopfWitness
  let g := su2RegularChartMap hopfSU2
  let L := fderiv ℝ g x
  have hx : x ∈ su2RegularChartDomain hopfSU2 := wzHopfWitness_chart
  have hN (y : Space3) : su3LastColumn (hopfSU2.field y) = su3North := by
    rw [hopfSU2_phase_form]
    exact embeddedSU2_lastColumn _ _
  have hEq : (su2StereoInv ∘ g) =ᶠ[𝓝 x] hopfSU2.field :=
    Filter.eventually_of_mem ((su2RegularChartDomain_open hopfSU2).mem_nhds hx)
      (fun y hy => su2RegularChartMap_northOn hopfSU2 y hy (hN y))
  have hAt : ContDiffAt ℝ 2 g x :=
    (su2RegularChartMap_smooth hopfSU2).contDiffAt ((su2RegularChartDomain_open hopfSU2).mem_nhds hx)
  have hg : HasFDerivAt g L x := (hAt.differentiableAt (by decide)).hasFDerivAt
  have hComp := ((su2StereoInv_contDiff 2).differentiable (by decide) (g x)).hasFDerivAt.comp x hg
  have hC := hComp.congr_of_eventuallyEq hEq.symm
  let P : Mat3 →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi ![
    Complex.reCLM.comp (su3EntryCLM 0 0),Complex.imCLM.comp (su3EntryCLM 0 0),
    Complex.reCLM.comp (su3EntryCLM 0 1),Complex.imCLM.comp (su3EntryCLM 0 1)]
  have hP : hopfRealParam = P ∘ hopfSU2.field := by
    funext y i
    rw [hopfRealParam_is_block]
    fin_cases i <;> rfl
  have hDC : fderiv ℝ hopfRealParam x = P.comp ((fderiv ℝ su2StereoInv (g x)).comp L) := by
    rw [hP,(P.hasFDerivAt.comp x hC).fderiv]
  have hp (v : Space3) (hv : L v = 0) : fderiv ℝ hopfRealParam x v = 0 := by
    rw [hDC]
    simp [ContinuousLinearMap.comp_apply,hv]
  let A := hopfSphereFrame (x 0) (x 1) (x 2)
  have hA : Function.Injective A.mulVec := by
    apply Matrix.mulVec_injective_iff_isUnit.2
    apply (Matrix.isUnit_iff_isUnit_det A).2
    apply isUnit_iff_ne_zero.2
    rw [hopfSphereFrame_det]
    exact neg_ne_zero.mpr (mul_ne_zero
      (Real.cos_pos_of_mem_Ioo ⟨by dsimp [x,wzHopfWitness]; linarith [Real.pi_pos],
        by dsimp [x,wzHopfWitness]; linarith [Real.pi_pos]⟩).ne'
      (Real.sin_pos_of_pos_of_lt_pi (by dsimp [x,wzHopfWitness]; linarith [Real.pi_pos])
        (by dsimp [x,wzHopfWitness]; linarith [Real.pi_pos])).ne')
  have hK : LinearMap.ker L.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.2
    intro v hv
    have h0 := hp v hv
    let w : Fin 4 → ℝ := Fin.cons 0 v
    have hV : (∑ j : Fin 3,v j • spaceBasis j) = v := by
      funext k
      simp [spaceBasis,Finset.sum_apply,Pi.single_apply]
    have hw : A.mulVec w = 0 := by
      funext i
      change (∑ j : Fin 4,A i j*w j) = 0
      rw [Fin.sum_univ_succ]
      simp only [w,Fin.cons_zero,Fin.cons_succ,mul_zero,zero_add]
      have hAB (j : Fin 3) : A i j.succ = (fderiv ℝ hopfRealParam x (spaceBasis j)) i :=
        hopfSphereFrame_derivative_column x i j
      simp_rw [hAB,mul_comm]
      change (∑ j : Fin 3, v j • fderiv ℝ hopfRealParam x (spaceBasis j)) i = 0
      simp_rw [← map_smul]
      rw [← map_sum]
      simp [hV,h0]
    have hW : w = 0 := hA (by simpa using hw)
    funext j
    exact congrFun hW j.succ
  change L.toLinearMap.det ≠ 0
  exact fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) hK

end SAQG.Foundation.WessZumino
