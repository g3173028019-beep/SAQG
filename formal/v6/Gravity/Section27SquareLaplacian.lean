import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Genuine two-dimensional flat Laplacian and Jacobian pullback
at the branch of the §27 physical cut, including at the branch point. -/
namespace SAQG.Full.Gravity.ProductScreen
open Complex InnerProductSpace Laplacian Filter Matrix
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 1200000

abbrev pillowSquare (z : ℂ) := z^2

def pillowSquareD : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := (2:ℝ) • ContinuousLinearMap.mul ℝ ℂ

theorem pillowSquareD_value (z v : ℂ) : pillowSquareD z v=2*z*v := by
  change (2:ℝ) • (z*v)=2*z*v
  rw [Complex.real_smul]
  norm_num [mul_assoc]

theorem pillow_square_real_derivative (z : ℂ) :
    HasFDerivAt pillowSquare (pillowSquareD z) z := by
  have X := (hasFDerivAt_id (𝕜:=ℝ) z).mul (hasFDerivAt_id (𝕜:=ℝ) z)
  convert X using 1
  · ext v
    exact pow_two v
  · ext v
    simp [pillowSquareD_value]
    ring

def pillowJacobianMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(pillowSquareD z 1).re, (pillowSquareD z I).re;
     (pillowSquareD z 1).im, (pillowSquareD z I).im]

theorem pillow_square_jacobian (z : ℂ) :
    (pillowJacobianMatrix z).det=4*Complex.normSq z := by
  rw [pillowJacobianMatrix,Matrix.det_fin_two]
  change (pillowSquareD z 1).re*(pillowSquareD z I).im-
    (pillowSquareD z I).re*(pillowSquareD z 1).im=4*Complex.normSq z
  norm_num [pillowSquareD_value,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

theorem pillow_square_orientation_off_branch (z : ℂ) (Z : z≠0) :
    0<(pillowJacobianMatrix z).det := by
  rw [pillow_square_jacobian]
  exact mul_pos (by norm_num) (Complex.normSq_pos.2 Z)

private theorem complex_bilinear_trace_mul (B : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) (w : ℂ) :
    B w w+B (w*I) (w*I)=Complex.normSq w*(B 1 1+B I I) := by
  have E₁ : w=w.re • (1:ℂ)+w.im • I := by
    apply Complex.ext <;> simp
  have E₂ : w*I=(-w.im) • (1:ℂ)+w.re • I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  calc
    _ = B (w.re • (1:ℂ)+w.im • I) (w.re • (1:ℂ)+w.im • I) +
        B ((-w.im) • (1:ℂ)+w.re • I) ((-w.im) • (1:ℂ)+w.re • I) := by
      simp only [←E₁,←E₂]
    _ = _ := by
      have A (L K : ℂ →L[ℝ] ℝ) (x : ℂ) : (L+K) x=L x+K x := rfl
      have S (c : ℝ) (L : ℂ →L[ℝ] ℝ) (x : ℂ) : (c • L) x=c*(L x) := rfl
      simp only [map_add,map_smul,A,S,smul_eq_mul,Complex.normSq_apply]
      ring

/-- The branch is conformal away from zero. The Laplace chain
rule below holds even at zero; the two Df terms cancel by I²=−1. -/
theorem pillow_square_laplacian_pullback (f : ℂ→ℝ) (z : ℂ)
    (F : ContDiffAt ℝ 2 f (z^2)) :
    Δ (f ∘ pillowSquare) z = (4*Complex.normSq z)*Δ f (z^2) := by
  have Hf : DifferentiableAt ℝ (fderiv ℝ f) (z^2) :=
    (F.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have X := (Hf.hasFDerivAt.comp z (pillow_square_real_derivative z)).clm_comp
    (pillowSquareD.hasFDerivAt (x:=z))
  have FH : ∀ᶠ t in 𝓝 (z^2), DifferentiableAt ℝ f t := by
    have E : ∀ᶠ t in 𝓝 (z^2), ContDiffAt ℝ 2 f t := F.eventually (by norm_num)
    exact E.mono fun _ h=>h.differentiableAt (by norm_num)
  have FE : fderiv ℝ (f ∘ pillowSquare) =ᶠ[𝓝 z]
      fun t=> (fderiv ℝ f (t^2)).comp (pillowSquareD t) := by
    filter_upwards [(pillow_square_real_derivative z).continuousAt.eventually FH] with t J
    rw [fderiv_comp t J (pillow_square_real_derivative t).differentiableAt,
      (pillow_square_real_derivative t).fderiv]
  have Y := (X.congr_of_eventuallyEq FE).fderiv
  let B := fderiv ℝ (fderiv ℝ f) (z^2)
  let D := fderiv ℝ f (z^2)
  have iter (v : ℂ) :
      fderiv ℝ (fderiv ℝ (f ∘ pillowSquare)) z v v =
        D (2*v*v)+ B (2*z*v) (2*z*v) := by
    rw [Y]
    change D (pillowSquareD v v)+B (pillowSquareD z v) (pillowSquareD z v)=_
    simp only [pillowSquareD_value]
  rw [laplacian_eq_iteratedFDeriv_complexPlane,laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [iter 1,iter I]
  have A : (2:ℂ)*I*I= -2 := by rw [mul_assoc,I_mul_I]; ring
  rw [A,map_neg]
  simp only [mul_one]
  have AA : B (2*z) (2*z)+B (2*z*I) (2*z*I)=
      (4*Complex.normSq z)*(B 1 1+B I I) := by
    rw [complex_bilinear_trace_mul B (2*z),map_mul]
    norm_num
  change D 2+B (2*z) (2*z)+(-D 2+B (2*z*I) (2*z*I))=
    (4*Complex.normSq z)*(B 1 1+B I I)
  have E : D 2+B (2*z) (2*z)+(-D 2+B (2*z*I) (2*z*I))=
      B (2*z) (2*z)+B (2*z*I) (2*z*I) := by ring
  rw [E,AA]

def pillowLiftDensity (f : ℂ→ℝ) (z : ℂ) : ℝ := 4*Complex.normSq z*f (z^2)

theorem pillow_lift_density_even (f : ℂ→ℝ) (z : ℂ) :
    pillowLiftDensity f (-z)=pillowLiftDensity f z := by
  unfold pillowLiftDensity
  rw [(show Even (2:ℕ) by decide).neg_pow,Complex.normSq_neg]

theorem pillow_lift_density_smooth (f : ℂ→ℝ)
    (F : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pillowLiftDensity f) := by
  have N : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Complex.normSq := by
    change ContDiff ℝ _ (fun z : ℂ=>z.re*z.re+z.im*z.im)
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have Sq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) pillowSquare := by unfold pillowSquare; fun_prop
  have K : ContDiff ℝ _ (fun z=>4*Complex.normSq z) := contDiff_const.mul N
  exact K.mul (F.comp Sq)

#print axioms pillow_square_real_derivative
#print axioms pillow_square_jacobian
#print axioms pillow_square_orientation_off_branch
#print axioms pillow_square_laplacian_pullback
#print axioms pillow_lift_density_even
#print axioms pillow_lift_density_smooth
end
end SAQG.Full.Gravity.ProductScreen
