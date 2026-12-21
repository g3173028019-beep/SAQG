import Dynamics.DressedSignedPolynomial
import Dynamics.OrderedBareBudget

/-! Fixed-column exclusion from the strict physical bare/loaded response
inequality, once the literal signed quadratic coefficient has been read. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem no_fixed_port_when_bare_scalar_differs [Nonempty κ]
    (E V : Matrix ι κ ℝ) (R : Matrix ι ι ℝ) (gBare gTarget : ℝ)
    (hE : E.transpose*E=1) (hV : V.transpose*V=1)
    (hIn : (E*E.transpose)*V=V)
    (hBare : E.transpose*R*E=gBare • (1:Matrix κ κ ℝ))
    (hDiff : gBare ≠ gTarget) :
    V.transpose*R*V ≠ gTarget • (1:Matrix κ κ ℝ) := by
  let U := E.transpose*V
  have hU : E*U=V := by unfold U; rwa [← Matrix.mul_assoc]
  have hUnit : U.transpose*U=1 := by
    have H : (E*U).transpose*(E*U)=1 := by rw [hU,hV]
    rwa [transpose_mul, ← Matrix.mul_assoc (U.transpose*E.transpose) E U,
      Matrix.mul_assoc U.transpose E.transpose E,hE,mul_one] at H
  have hComp : V.transpose*R*V=gBare • (1:Matrix κ κ ℝ) := by
    calc
      _ = U.transpose*(E.transpose*R*E)*U := by simp only [← hU,transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hBare,Matrix.mul_smul,Matrix.smul_mul,mul_one,hUnit]
  intro hFit
  let z := Classical.choice (inferInstance : Nonempty κ)
  have hz := congrArg (fun A : Matrix κ κ ℝ => A z z) (hComp.symm.trans hFit)
  apply hDiff
  simpa [Matrix.smul_apply,Matrix.one_apply] using hz

#print axioms no_fixed_port_when_bare_scalar_differs
end SAQG.Full.Dynamics
