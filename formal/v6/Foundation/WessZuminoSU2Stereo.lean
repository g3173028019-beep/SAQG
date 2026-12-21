import Foundation.WessZuminoSU3PoleSmooth

/-! A genuine punctured-S³ chart on the actual embedded SU(2) matrices.
Both formulas arise by restricting the proved SU(3) unit-column
stereography to the real four-plane (w,0,z), not by assuming a sphere
model or mapping degree. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

def su2StereoLift (U : Mat3) : SU3Column := ![U 0 1,0,U 0 0]
def su2StereoPad (p : Space3) : Real5 := ![p 0,p 1,0,0,p 2]
def su2StereoCrop (p : Real5) : Space3 := ![p 0,p 1,p 4]
def su2StereoOpen : Set Mat3 := su2StereoLift ⁻¹' su3StereoOpen

noncomputable def su2Stereo (U : Mat3) : Space3 :=
  su2StereoCrop (su3Stereo (su2StereoLift U))

noncomputable def su2StereoInv (p : Space3) : Mat3 :=
  let v := su3StereoInv (su2StereoPad p)
  embeddedSU2Block (v 2) (v 0)

theorem su2StereoPadCrop (p : Space3) : su2StereoCrop (su2StereoPad p) = p := by
  funext i
  fin_cases i <;> rfl

theorem su2Stereo_lift_of_inv (p : Space3) :
    su2StereoLift (su2StereoInv p) = su3StereoInv (su2StereoPad p) := by
  funext i
  fin_cases i
  · rfl
  · change 0 = su3StereoInv (su2StereoPad p) 1
    unfold su3StereoInv su3Assemble5
    apply Complex.ext <;> simp [su2StereoPad,Pi.smul_apply]
  · rfl

theorem su2Stereo_pad_of_lift (U : Mat3) :
    su2StereoPad (su2Stereo U) = su3Stereo (su2StereoLift U) := by
  funext i
  fin_cases i <;> simp [su2StereoPad,su2StereoCrop,su2Stereo,su3Stereo,
    su3Horizontal5,su2StereoLift,Pi.smul_apply]

theorem su2StereoInv_in_fiber (p : Space3) :
    su2StereoInv p ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
      su3LastColumn (su2StereoInv p) = su3North := by
  let v := su3StereoInv (su2StereoPad p)
  have hunit : IsSU3UnitColumn (su2StereoLift (su2StereoInv p)) := by
    rw [su2Stereo_lift_of_inv]
    exact su3StereoInv_unit _
  have hnorm : ‖v 2‖^2+‖v 0‖^2=1 := by
    change ‖v 0‖^2+‖(0:ℂ)‖^2+‖v 2‖^2=1 at hunit
    simp only [norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] at hunit
    linarith
  exact ⟨embeddedUnitSU2_specialUnitary _ _ hnorm, embeddedSU2_lastColumn _ _⟩

theorem su2Stereo_mem_open_of_inv (p : Space3) : su2StereoInv p ∈ su2StereoOpen := by
  change su2StereoLift (su2StereoInv p) ∈ su3StereoOpen
  rw [su2Stereo_lift_of_inv]
  exact (su3StereoInv_latitude_lt _).ne

theorem su2Stereo_inv (p : Space3) : su2Stereo (su2StereoInv p) = p := by
  simp only [su2Stereo,su2Stereo_lift_of_inv,su3Stereo_inv,su2StereoPadCrop]

theorem su2StereoInv_stereo (U : Mat3)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hN : su3LastColumn U = su3North) (hO : U ∈ su2StereoOpen) :
    su2StereoInv (su2Stereo U) = U := by
  obtain ⟨z,w,hzw,hUzw⟩ := (su3LastColumn_stabilizer_exact U hU).mp hN
  have hunit : IsSU3UnitColumn (su2StereoLift U) := by
    rw [hUzw]
    change ‖w‖^2+‖(0:ℂ)‖^2+‖z‖^2=1
    simpa [add_comm] using hzw
  have hV : su3StereoInv (su2StereoPad (su2Stereo U)) = su2StereoLift U := by
    rw [su2Stereo_pad_of_lift, su3StereoInv_stereo _ hunit (su3StereoOpen_in_pole _ hO)]
  change embeddedSU2Block
    (su3StereoInv (su2StereoPad (su2Stereo U)) 2)
    (su3StereoInv (su2StereoPad (su2Stereo U)) 0) = U
  rw [hV,hUzw]
  rfl

theorem su2StereoLift_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n su2StereoLift := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact (su3EntryCLM 0 1).contDiff
  · exact contDiff_const
  · exact (su3EntryCLM 0 0).contDiff

theorem su2StereoOpen_isOpen : IsOpen su2StereoOpen :=
  su3StereoOpen_isOpen.preimage (su2StereoLift_contDiff 0).continuous

theorem su2Stereo_contDiffOn (n : WithTop ℕ∞) : ContDiffOn ℝ n su2Stereo su2StereoOpen := by
  have hc : ContDiff ℝ n su2StereoCrop := by
    apply contDiff_pi.2
    intro i
    fin_cases i
    · exact (ContinuousLinearMap.proj 0 : Real5 →L[ℝ] ℝ).contDiff
    · exact (ContinuousLinearMap.proj 1 : Real5 →L[ℝ] ℝ).contDiff
    · exact (ContinuousLinearMap.proj 4 : Real5 →L[ℝ] ℝ).contDiff
  exact hc.comp_contDiffOn ((su3Stereo_contDiffOn n).comp
    (su2StereoLift_contDiff n).contDiffOn (fun _ hx => hx))

theorem su2StereoInv_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n su2StereoInv := by
  have hp : ContDiff ℝ n su2StereoPad := by
    apply contDiff_pi.2
    intro i
    fin_cases i
    · exact (ContinuousLinearMap.proj 0 : Space3 →L[ℝ] ℝ).contDiff
    · exact (ContinuousLinearMap.proj 1 : Space3 →L[ℝ] ℝ).contDiff
    · exact contDiff_const
    · exact contDiff_const
    · exact (ContinuousLinearMap.proj 2 : Space3 →L[ℝ] ℝ).contDiff
  have hv := (su3StereoInv_contDiff n).comp hp
  have h2 := (ContinuousLinearMap.proj 2 : SU3Column →L[ℝ] ℂ).contDiff.comp hv
  have h0 := (ContinuousLinearMap.proj 0 : SU3Column →L[ℝ] ℂ).contDiff.comp hv
  exact (embeddedSU2Block_contDiff n).comp (h2.prodMk h0)

end SAQG.Foundation.WessZumino
