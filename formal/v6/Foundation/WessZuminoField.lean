import Foundation.WessZuminoAlgebra
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Module.Star

/-! Local ungauged Wess--Zumino variation from a genuine smooth
SU(3)-valued field. The displayed matrix currents and their mixed
derivatives are built by real Fréchet differentiation of that field. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Matrix Matrix.Norms.L2Operator
namespace SAQG.Foundation.WessZumino

noncomputable scoped instance matrixRealNormedAlgebra : NormedAlgebra ℝ Mat3 :=
  NormedAlgebra.restrictScalars ℝ ℂ Mat3
open scoped SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SmoothSU3 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  field : E → Mat3
  smooth : ContDiff ℝ 2 field
  unitary_det : ∀ x, field x ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ

noncomputable def daggerCLM : Mat3 →L[ℝ] Mat3 :=
  (starL' ℝ : Mat3 ≃L[ℝ] Mat3).toContinuousLinearMap

noncomputable def traceCLM : Mat3 →L[ℝ] ℂ :=
  (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap

noncomputable def dM (f : E → Mat3) (x a : E) : Mat3 := fderiv ℝ f x a

noncomputable def dC (f : E → ℂ) (x a : E) : ℂ := fderiv ℝ f x a

noncomputable def invField (U : SmoothSU3 E) (x : E) : Mat3 :=
  star (U.field x)

theorem field_unitary (U : SmoothSU3 E) (x : E) : U.field x ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  (Matrix.mem_specialUnitaryGroup_iff.mp (U.unitary_det x)).1

theorem invField_left (U : SmoothSU3 E) (x : E) : invField U x * U.field x = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (field_unitary U x)

theorem invField_right (U : SmoothSU3 E) (x : E) : U.field x * invField U x = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (field_unitary U x)

theorem field_det_one (U : SmoothSU3 E) (x : E) : (U.field x).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.mp (U.unitary_det x)).2

theorem invField_smooth (U : SmoothSU3 E) : ContDiff ℝ 2 (invField U) :=
  daggerCLM.contDiff.comp U.smooth

theorem dM_mul {f g : E → Mat3} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : E) :
    dM (fun y => f y * g y) x a = f x * dM g x a + dM f x a * g x := by
  change fderiv ℝ (f*g) x a = _
  rw [(hf.hasFDerivAt.mul' hg.hasFDerivAt).fderiv]
  rfl

theorem dM_sub {f g : E → Mat3} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : E) :
    dM (fun y => f y - g y) x a = dM f x a - dM g x a := by
  change fderiv ℝ (f-g) x a = _
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl

theorem dM_star {f : E → Mat3} {x : E} (hf : DifferentiableAt ℝ f x) (a : E) :
    dM (fun y => star (f y)) x a = star (dM f x a) := by
  change fderiv ℝ (daggerCLM ∘ f) x a = daggerCLM (fderiv ℝ f x a)
  rw [(daggerCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  rfl

theorem dC_trace {f : E → Mat3} {x : E} (hf : DifferentiableAt ℝ f x) (a : E) :
    dC (fun y => Matrix.trace (f y)) x a = Matrix.trace (dM f x a) := by
  change fderiv ℝ (traceCLM ∘ f) x a = traceCLM (fderiv ℝ f x a)
  rw [(traceCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  rfl

theorem dM_constant (A : Mat3) (x a : E) : dM (fun _ => A) x a = 0 := by
  change fderiv ℝ (Function.const E A) x a = _
  rw [fderiv_const]
  rfl

noncomputable def current (U : SmoothSU3 E) (x a : E) : Mat3 :=
  invField U x * dM U.field x a

theorem inverse_variation (U : SmoothSU3 E) (x a : E) :
    dM (invField U) x a = - (current U x a * invField U x) := by
  have hea : (fun y => invField U y * U.field y) = (fun _ => (1 : Mat3)) :=
    funext (invField_left U)
  have he := congrArg (fun f : E → Mat3 => dM f x a) hea
  rw [dM_constant, dM_mul ((invField_smooth U).differentiable (by decide) x)
    (U.smooth.differentiable (by decide) x)] at he
  have hEq := congrArg (fun M : Mat3 => M * invField U x) (eq_neg_of_add_eq_zero_right he)
  change dM (invField U) x a * U.field x * invField U x =
      -(invField U x * dM U.field x a) * invField U x at hEq
  rw [mul_assoc (dM (invField U) x a),invField_right U,mul_one,neg_mul] at hEq
  exact hEq

theorem current_skewHermitian (U : SmoothSU3 E) (x a : E) :
    star (current U x a) = -current U x a := by
  have hea : (fun y => invField U y * U.field y) = (fun _ => (1 : Mat3)) :=
    funext (invField_left U)
  have he := congrArg (fun f : E → Mat3 => dM f x a) hea
  rw [dM_constant,dM_mul ((invField_smooth U).differentiable (by decide) x)
    (U.smooth.differentiable (by decide) x)] at he
  change invField U x * dM U.field x a + dM (fun y => star (U.field y)) x a * U.field x = 0 at he
  rw [dM_star (U.smooth.differentiable (by decide) x)] at he
  unfold current
  rw [star_mul]
  change star (dM U.field x a) * star (star (U.field x)) = _
  rw [star_star]
  exact eq_neg_of_add_eq_zero_right he

theorem dM_contDiff_one (U : SmoothSU3 E) (a : E) :
    ContDiff ℝ 1 (fun x => dM U.field x a) :=
  (ContinuousLinearMap.apply ℝ Mat3 a).contDiff.comp (U.smooth.fderiv_right (by decide))

theorem current_contDiff_one (U : SmoothSU3 E) (a : E) :
    ContDiff ℝ 1 (fun x => current U x a) :=
  ((invField_smooth U).of_le (by decide)).mul (dM_contDiff_one U a)

theorem d2M_apply (U : SmoothSU3 E) (x a b : E) :
    dM (fun y => dM U.field y b) x a = fderiv ℝ (fderiv ℝ U.field) x a b := by
  let L := ContinuousLinearMap.apply ℝ Mat3 b
  have hD : DifferentiableAt ℝ (fderiv ℝ U.field) x :=
    (U.smooth.fderiv_right (m := 1) (by decide)).differentiable (by decide) x
  change fderiv ℝ (L ∘ fderiv ℝ U.field) x a = _
  rw [(L.hasFDerivAt.comp x hD.hasFDerivAt).fderiv]
  rfl

theorem d2M_symm (U : SmoothSU3 E) (x a b : E) :
    dM (fun y => dM U.field y b) x a = dM (fun y => dM U.field y a) x b := by
  rw [d2M_apply,d2M_apply]
  exact U.smooth.contDiffAt.isSymmSndFDerivAt (by simp) a b

noncomputable def dcurrent (U : SmoothSU3 E) (x a b : E) : Mat3 :=
  dM (fun y => current U y b) x a

theorem dcurrent_formula (U : SmoothSU3 E) (x a b : E) :
    dcurrent U x a b = invField U x * dM (fun y => dM U.field y b) x a -
      current U x a * current U x b := by
  unfold dcurrent
  rw [show (fun y => current U y b) = (fun y => invField U y * dM U.field y b) by rfl,
    dM_mul ((invField_smooth U).differentiable (by decide) x)
      ((dM_contDiff_one U b).differentiable (by decide) x),inverse_variation]
  unfold current
  noncomm_ring

/-- Maurer--Cartan, derived from real C² differentiation of a genuine
SU(3) field and its true inverse. The directions may be spacetime
coordinates, extension coordinates, or a variation direction. -/
theorem maurerCartan (U : SmoothSU3 E) (x a b : E) :
    dcurrent U x a b - dcurrent U x b a = -comm (current U x a) (current U x b) := by
  rw [dcurrent_formula,dcurrent_formula,d2M_symm U x a b]
  unfold comm
  noncomm_ring

theorem current_variation (U : SmoothSU3 E) (x v a : E) :
    dcurrent U x v a = dcurrent U x a v + comm (current U x a) (current U x v) := by
  have h := maurerCartan U x v a
  rw [comm_swap,neg_neg] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end SAQG.Foundation.WessZumino
