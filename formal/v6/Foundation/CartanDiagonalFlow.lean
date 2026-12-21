import Foundation.ChiralCompactFlux
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Actual smooth diagonal SU(3) fields and their exact Cartan
Maurer–Cartan currents. These will realize open-bulk flux profiles;
no periodic or sewn identifications are inferred. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexConjugate
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def cartanPhase (r : ℝ) : ℂ := Complex.exp ((r:ℂ)*Complex.I)

theorem cartanPhase_add (r s : ℝ) : cartanPhase (r+s) = cartanPhase r*cartanPhase s := by
  simp [cartanPhase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem cartanPhase_unit (r : ℝ) : conj (cartanPhase r)*cartanPhase r = 1 := by
  unfold cartanPhase
  rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,
    neg_add_cancel,Complex.exp_zero]

noncomputable def cartanDiagCLM : (Fin 3 → ℂ) →L[ℝ] Mat3 :=
  (Matrix.diagonalLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap

theorem cartanDiagonal_star (d : Fin 3 → ℂ) :
    star (Matrix.diagonal d) = Matrix.diagonal (fun i => conj (d i)) := by
  ext i j
  by_cases h : i=j <;> simp [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.diagonal,h,eq_comm]

theorem cartanPhaseDiagonal_specialUnitary (θ : Fin 3 → ℝ)
    (hθ : θ 0+θ 1+θ 2=0) : Matrix.diagonal (fun i => cartanPhase (θ i)) ∈
      Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    simp only [cartanDiagonal_star,Matrix.diagonal_mul_diagonal,cartanPhase_unit,Matrix.diagonal_one]
  · rw [Matrix.det_diagonal,Fin.prod_univ_three,← cartanPhase_add,← cartanPhase_add,hθ]
    simp [cartanPhase]

noncomputable def cartanPhaseField (θ : E → Fin 3 → ℝ)
    (hθ : ∀ i, ContDiff ℝ 2 (fun x => θ x i))
    (hsum : ∀ x, θ x 0+θ x 1+θ x 2=0) : SmoothSU3 E where
  field x := Matrix.diagonal (fun i => cartanPhase (θ x i))
  smooth := by
    apply cartanDiagCLM.contDiff.comp
    apply contDiff_pi.2
    intro i
    have ht := Complex.ofRealCLM.contDiff.comp (hθ i)
    exact Complex.contDiff_exp.comp (ht.mul contDiff_const)
  unitary_det x := cartanPhaseDiagonal_specialUnitary (θ x) (hsum x)

theorem cartanPhaseField_derivative (θ : E → Fin 3 → ℝ)
    (hθ : ∀ i, ContDiff ℝ 2 (fun x => θ x i))
    (hsum : ∀ x, θ x 0+θ x 1+θ x 2=0) (x a : E) :
    dM (cartanPhaseField θ hθ hsum).field x a =
      Matrix.diagonal (fun i => cartanPhase (θ x i) * ((dR (fun y => θ y i) x a:ℝ):ℂ) * Complex.I) := by
  let D (i : Fin 3) : E →L[ℝ] ℂ := cartanPhase (θ x i) •
    (ContinuousLinearMap.mul ℝ ℂ).flip Complex.I ∘L
      Complex.ofRealCLM ∘L fderiv ℝ (fun y => θ y i) x
  have hP : HasFDerivAt (fun y i => cartanPhase (θ y i)) (ContinuousLinearMap.pi D) x := by
    apply hasFDerivAt_pi.2
    intro i
    have hR := (hθ i).differentiable (by decide) x
    have hC : HasFDerivAt (fun y => (θ y i:ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ (fun y => θ y i) x) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hR.hasFDerivAt
    have hI : HasFDerivAt (fun y => (θ y i:ℂ)*Complex.I)
        ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I ∘L
          Complex.ofRealCLM ∘L fderiv ℝ (fun y => θ y i) x) x :=
      ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).hasFDerivAt.comp x hC
    exact hI.cexp
  have hU : HasFDerivAt (cartanPhaseField θ hθ hsum).field
      (cartanDiagCLM ∘L ContinuousLinearMap.pi D) x :=
    cartanDiagCLM.hasFDerivAt.comp x hP
  rw [dM,hU.fderiv]
  change Matrix.diagonal (fun i => D i a) = _
  apply congrArg (fun v : Fin 3 → ℂ => Matrix.diagonal v)
  funext i
  change cartanPhase (θ x i) * (((dR (fun y => θ y i) x a:ℝ):ℂ)*Complex.I) = _
  ring

theorem cartanPhaseField_current (θ : E → Fin 3 → ℝ)
    (hθ : ∀ i, ContDiff ℝ 2 (fun x => θ x i))
    (hsum : ∀ x, θ x 0+θ x 1+θ x 2=0) (x a : E) :
    current (cartanPhaseField θ hθ hsum) x a =
      Matrix.diagonal (fun i => ((dR (fun y => θ y i) x a:ℝ):ℂ)*Complex.I) := by
  rw [current,cartanPhaseField_derivative]
  change star (Matrix.diagonal (fun i => cartanPhase (θ x i))) * _ = _
  rw [cartanDiagonal_star,Matrix.diagonal_mul_diagonal]
  apply congrArg (fun v : Fin 3 → ℂ => Matrix.diagonal v)
  funext i
  rw [← mul_assoc,← mul_assoc,cartanPhase_unit,one_mul]

end SAQG.Foundation.WessZumino
