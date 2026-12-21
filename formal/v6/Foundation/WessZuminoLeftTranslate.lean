import Foundation.WessZuminoBox

/-! Constant left translation of a genuine SU(3)-valued extension
does not change the Maurer–Cartan or WZ cube density. Thus a
translated SU(2) fiber needs no independent period normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def leftTranslateSU3 (P : Mat3) (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (U : SmoothSU3 E) : SmoothSU3 E where
  field x := P * U.field x
  smooth := contDiff_const.mul U.smooth
  unitary_det x := mul_mem hP (U.unitary_det x)

theorem leftTranslate_current (P : Mat3) (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (U : SmoothSU3 E) (x a : E) :
    current (leftTranslateSU3 P hP U) x a = current U x a := by
  have hL := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hP).1
  have hU := (U.smooth.differentiable (by decide) x).hasFDerivAt
  have hd : dM (leftTranslateSU3 P hP U).field x a = P * dM U.field x a := by
    unfold dM
    change fderiv ℝ (fun y => P * U.field y) x a = P * fderiv ℝ U.field x a
    rw [(hU.const_mul P).fderiv]
    rfl
  unfold current invField
  rw [hd]
  change star (P*U.field x) * (P*dM U.field x a) = star (U.field x) * dM U.field x a
  rw [star_mul,mul_assoc,← mul_assoc (star P),hL,one_mul]

theorem leftTranslate_cartanDensity (P : Mat3) (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (U : SmoothSU3 E) (x a b c : E) :
    cartanDensity (leftTranslateSU3 P hP U) a b c x = cartanDensity U a b c x := by
  simp only [cartanDensity,leftTranslate_current]

theorem leftTranslate_boxWZ (P : Mat3) (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (U : SmoothSU3 VariationChart) (a b : Space3) (t : ℝ) :
    boxWZ (leftTranslateSU3 P hP U) a b t = boxWZ U a b t := by
  simp only [boxWZ,chartCube,cubeDensity,leftTranslate_current]

end SAQG.Foundation.WessZumino
