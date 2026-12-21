import Gravity.MaterialCKQuietArcDrive
import Gravity.MaterialActualMovingFrameCorrection
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Exact first-order cancellation of the undriven reference residual
once its actual derivative has been identified by the finite rows.
The normal itself moves with ε: its contribution is included rather
than dropping it by treating Ehat as fixed. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open Filter Set
open scoped Matrix.Norms.Operator Topology
noncomputable section
set_option maxHeartbeats 1150000

private theorem actual_fixed_projection_deriv (κ : ℝ) (E : Tangent) {B : ℝ→Tangent}
    {W : Tangent} (h : HasDerivAt B W 0) :
    HasDerivAt (fun ε=>targetPair κ (B ε) E) (targetPair κ W E) 0 := by
  let L := (targetLowering κ E).toContinuousLinearMap
  have H := (L.hasFDerivAt.comp 0 h.hasFDerivAt).hasDerivAt
  change HasDerivAt (fun ε=>L (B ε)) (L ((ContinuousLinearMap.toSpanSingleton ℝ W) 1)) 0 at H
  change HasDerivAt (fun ε=>L (B ε)) (L W) 0
  simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using H

private theorem actual_normal_correction_amplitude_deriv (κ : ℝ) (Y E : Tangent) :
    HasDerivAt (fun ε : ℝ => ε*targetPair κ E Y/actualMaterialLaunchLapse κ ε Y)
      (targetPair κ E Y) 0 := by
  let R := targetPair κ E Y
  let S := targetPair κ Y Y
  have H : HasDerivAt (fun ε : ℝ=>1+ε^2*S) 0 0 := by
    simpa [id_eq]
      using ((((hasDerivAt_id (0:ℝ)).fun_pow 2).mul_const S).const_add 1)
  have K := H.sqrt (by norm_num)
  have D : HasDerivAt (fun ε : ℝ=>actualMaterialLaunchLapse κ ε Y) 0 0 := by
    change HasDerivAt (fun ε : ℝ=>Real.sqrt (1+ε^2*S)) 0 0
    simpa only [zero_div] using K
  have e : actualMaterialLaunchLapse κ 0 Y=1 := by simp [actualMaterialLaunchLapse]
  have P := ((hasDerivAt_id (0:ℝ)).mul_const R).div D (by rw [e]; exact one_ne_zero)
  change HasDerivAt ((fun ε : ℝ=>ε*R) / fun ε=>actualMaterialLaunchLapse κ ε Y) R 0
  simpa only [id_eq,e,mul_one,one_mul,zero_mul,mul_zero,sub_zero,one_pow,div_one] using P

/-- Both the undriven physical response and rotation of the testing
frame are present. Only their actual width/tangent orthogonalities
are needed for the projection to have vanishing first derivative. -/
theorem original_actual_moving_normal_undriven_projection_cancels
    (κ : ℝ) (X Y E : Tangent) {B : ℝ→Tangent} {W : Tangent}
    (hB : HasDerivAt B W 0)
    (hEW : targetPair κ W E=0)
    (hXB : targetPair κ X (B 0)=0) (hEB : targetPair κ E (B 0)=0) :
    let f := fun ε=> targetPair κ (actualCorrectedMovingNormal κ ε X Y E) (B ε)
    f 0=0 ∧ HasDerivAt f 0 0 ∧ Tendsto (fun ε=>f ε/ε) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  let n := fun ε : ℝ => ε*targetPair κ E Y/actualMaterialLaunchLapse κ ε Y
  let b := fun ε => targetPair κ (B ε) E + n ε*targetPair κ (B ε) X
  let f := fun ε => targetPair κ (actualCorrectedMovingNormal κ ε X Y E) (B ε)
  have N : n 0=0 := by simp [n]
  have T : f=b := by
    funext ε
    unfold f b actualCorrectedMovingNormal
    rw [targetPair_add_left]
    change targetPair κ E (B ε)+(targetLowering κ (B ε)) (n ε • X)=_
    rw [map_smul]
    change targetPair κ E (B ε)+n ε*targetPair κ X (B ε)=_
    rw [targetPair_symm κ E (B ε),targetPair_symm κ X (B ε)]
  have hX : targetPair κ (B 0) X=0 := (targetPair_symm κ (B 0) X).trans hXB
  have hE : targetPair κ (B 0) E=0 := (targetPair_symm κ (B 0) E).trans hEB
  have F0 : f 0=0 := by rw [T]; simp [b,hE,N]
  have D := (actual_fixed_projection_deriv κ E hB).add
    ((actual_normal_correction_amplitude_deriv κ Y E).mul (actual_fixed_projection_deriv κ X hB))
  have F1 : HasDerivAt f 0 0 := by
    rw [T]
    change HasDerivAt b _ _ at D
    simpa only [hEW,hX,N,mul_zero,zero_mul,zero_add,add_zero,zero_div] using D
  refine ⟨F0,F1,?_⟩
  have Q := F1.tendsto_slope
  simpa only [slope_fun_def_field,sub_zero,F0] using Q

#print axioms original_actual_moving_normal_undriven_projection_cancels
end
end SAQG.Sections.Gravity.MaterialGramConnection
