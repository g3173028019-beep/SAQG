import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! §5.7 at a fixed finite regulator: the Hessian of M W, its actual
inverse, and the field-dependent part of the finite fluctuation logdet.
The positive Hessian is the original stable-saddle premise. -/
noncomputable section
open Matrix
namespace SAQG.Quantum.Section05

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def commonHessian (W : (ι→ℝ)→ℝ) (q : ι→ℝ) : Matrix ι ι ℝ :=
  fun i j=>iteratedFDeriv ℝ 2 W q ![Pi.single i 1,Pi.single j 1]

def commonOneLoopRelative (W : (ι→ℝ)→ℝ) (q q₀ : ι→ℝ) : ℝ :=
  (Real.log (commonHessian W q).det-Real.log (commonHessian W q₀).det)/2

theorem common_hessian_extensive (W : (ι→ℝ)→ℝ) (q : ι→ℝ) (M : ℝ)
    (hW : ContDiffAt ℝ 2 W q) :
    commonHessian (fun r=>M*W r) q=M • commonHessian W q := by
  ext i j
  change iteratedFDeriv ℝ 2 (fun r=>M • W r) q ![Pi.single i 1,Pi.single j 1] =
    M * iteratedFDeriv ℝ 2 W q ![Pi.single i 1,Pi.single j 1]
  rw [iteratedFDeriv_const_smul_apply' hW] 
  rfl

theorem common_actual_saddle_propagator (W : (ι→ℝ)→ℝ) (q : ι→ℝ) (M : ℝ)
    (hW : ContDiffAt ℝ 2 W q) (hQ : (commonHessian W q).PosDef) (hM : 0<M) :
    (commonHessian (fun r=>M*W r) q)⁻¹=M⁻¹ • (commonHessian W q)⁻¹ := by
  rw [common_hessian_extensive W q M hW]
  let _ : Invertible M := invertibleOfNonzero hM.ne'
  rw [Matrix.inv_smul (commonHessian W q) M (isUnit_iff_ne_zero.mpr hQ.det_pos.ne'),invOf_eq_inv]

private theorem extensive_hessian_logdet (W : (ι→ℝ)→ℝ) (q : ι→ℝ) (M : ℝ)
    (hW : ContDiffAt ℝ 2 W q) (hQ : (commonHessian W q).PosDef) (hM : 0<M) :
    Real.log (commonHessian (fun r=>M*W r) q).det =
      (Fintype.card ι:ℝ)*Real.log M+Real.log (commonHessian W q).det := by
  rw [common_hessian_extensive W q M hW,Matrix.det_smul,
    Real.log_mul (pow_ne_zero _ hM.ne') hQ.det_pos.ne',Real.log_pow]

theorem common_actual_one_loop_order_one (W : (ι→ℝ)→ℝ) (q q₀ : ι→ℝ) (M : ℝ)
    (hW : ContDiffAt ℝ 2 W q) (hW₀ : ContDiffAt ℝ 2 W q₀)
    (hQ : (commonHessian W q).PosDef) (hQ₀ : (commonHessian W q₀).PosDef)
    (hM : 0<M) :
    commonOneLoopRelative (fun r=>M*W r) q q₀ = commonOneLoopRelative W q q₀ := by
  unfold commonOneLoopRelative
  rw [extensive_hessian_logdet W q M hW hQ hM,extensive_hessian_logdet W q₀ M hW₀ hQ₀ hM]
  ring

#print axioms common_hessian_extensive
#print axioms common_actual_saddle_propagator
#print axioms common_actual_one_loop_order_one
end SAQG.Quantum.Section05
