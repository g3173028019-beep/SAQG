import Gravity.MaterialActualBoundaryCurrent
import Gravity.Section11SolutionMeasure
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! §11.2 symplectic current of the lifted histories. The second jet of
the output map is cancelled by actual Schwarz symmetry; the true §9
Euler/mark improvement contributes zero on shell and to linearized
directions. This does not assume a full dynamical right inverse. -/
open SAQG.Sections.Gravity.MaterialGramConnection
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def measuredCurrentPullback (F : X → Y) (Θ : Y → Y →L[ℝ] ℝ) (x : X) : X →L[ℝ] ℝ :=
  (Θ (F x)).comp (fderiv ℝ F x)

def actualExteriorCurrent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Θ : V → V →L[ℝ] ℝ) (x v w : V) : ℝ :=
  (fderiv ℝ Θ x v) w-(fderiv ℝ Θ x w) v

theorem original_boundary_current_pullback_via_true_second_jet
    (F : X → Y) (Θ : Y → Y →L[ℝ] ℝ)
    (F2 : ContDiff ℝ 2 F) {x : X} (D : DifferentiableAt ℝ Θ (F x))
    (v w : X) :
    actualExteriorCurrent (measuredCurrentPullback F Θ) x v w =
      actualExteriorCurrent Θ (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  have A : DifferentiableAt ℝ F x := F2.differentiable (by norm_num) x
  have B : ContDiff ℝ 1 (fderiv ℝ F) := F2.fderiv_right (by norm_num)
  have S := F2.contDiffAt.isSymmSndFDerivAt (x:=x) (by simp)
  have P (a b : X) :
      (fderiv ℝ (measuredCurrentPullback F Θ) x a) b =
      (fderiv ℝ Θ (F x) (fderiv ℝ F x a)) (fderiv ℝ F x b) +
        Θ (F x) (fderiv ℝ (fderiv ℝ F) x a b) := by
    have H := (D.hasFDerivAt.comp x A.hasFDerivAt).clm_comp
      (B.differentiable (by norm_num) x).hasFDerivAt
    have Q := congrArg (fun T : X →L[ℝ] X →L[ℝ] ℝ => T a b) H.fderiv
    rw [add_comm]
    change (fderiv ℝ (fun y => Θ (F y) ∘L fderiv ℝ F y) x a) b = _
    simp [ContinuousLinearMap.compL_apply] at Q
    exact Q
  rw [actualExteriorCurrent,P,P,actualExteriorCurrent,S.eq v w]
  ring

def actualLiftedBoundaryPotential (F : X → Y) (Θ : Y → Y →L[ℝ] ℝ)
    (E L : X → ℝ) (B P : X → X →L[ℝ] ℝ) (x : X) :
    X →L[ℝ] ℝ :=
  measuredCurrentPullback F Θ x + (2*E x) • B x + L x • P x

theorem original_lifted_on_shell_boundary_symplectic_equals_physical
    (F : X → Y) (Θ : Y → Y →L[ℝ] ℝ)
    (F2 : ContDiff ℝ 2 F) {x : X} (D : DifferentiableAt ℝ Θ (F x))
    (E L : X → ℝ) (B P : X → X →L[ℝ] ℝ)
    (DE : DifferentiableAt ℝ E x) (DL : DifferentiableAt ℝ L x)
    (DB : DifferentiableAt ℝ B x) (DP : DifferentiableAt ℝ P x)
    (E0 : E x=0) (L0 : L x=0) (v w : X)
    (Ev : fderiv ℝ E x v=0) (Ew : fderiv ℝ E x w=0)
    (Lv : fderiv ℝ L x v=0) (Lw : fderiv ℝ L x w=0) :
    actualExteriorCurrent (actualLiftedBoundaryPotential F Θ E L B P) x v w =
      actualExteriorCurrent Θ (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  have A : DifferentiableAt ℝ F x := F2.differentiable (by norm_num) x
  have FF : ContDiff ℝ 1 (fderiv ℝ F) := F2.fderiv_right (by norm_num)
  have H := (D.hasFDerivAt.comp x A.hasFDerivAt).clm_comp
    (FF.differentiable (by norm_num) x).hasFDerivAt
  have J := DE.hasFDerivAt.const_mul 2 |>.smul DB.hasFDerivAt
  have K := DL.hasFDerivAt.smul DP.hasFDerivAt
  have R := (H.add J |>.add K).fderiv
  have deriv_pull := H.fderiv
  have C (a b : X) (ea : fderiv ℝ E x a=0) (la : fderiv ℝ L x a=0) :
      (fderiv ℝ (actualLiftedBoundaryPotential F Θ E L B P) x a) b =
        (fderiv ℝ (measuredCurrentPullback F Θ) x a) b := by
    have D₁ := congrArg (fun T : X →L[ℝ] X →L[ℝ] ℝ => T a b) R
    have D₂ := congrArg (fun T : X →L[ℝ] X →L[ℝ] ℝ => T a b) deriv_pull
    simp [ContinuousLinearMap.compL_apply,E0,L0,ea,la] at D₁
    simp [ContinuousLinearMap.compL_apply] at D₂
    exact D₁.trans D₂.symm
  rw [actualExteriorCurrent,C v w Ev Lv,C w v Ew Lw,← actualExteriorCurrent,
    original_boundary_current_pullback_via_true_second_jet F Θ F2 D]

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.original_boundary_current_pullback_via_true_second_jet
#print axioms SAQG.Sections.Gravity.Section11.original_lifted_on_shell_boundary_symplectic_equals_physical
#print axioms SAQG.Sections.Gravity.MaterialGramConnection.original_actual_metric_work_boundary_product_rule
#print axioms SAQG.Sections.Gravity.MaterialGramConnection.original_material_improvement_on_shell_variation
