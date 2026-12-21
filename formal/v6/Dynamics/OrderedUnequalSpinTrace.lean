import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! Source §17 1+1 Dirac pseudoscalar spin trace before phase-space integration.
The scalar contribution is on the same two gaps, not an independent fit. -/
namespace SAQG.Full.Dynamics
open Matrix
open scoped Matrix
noncomputable section
set_option maxHeartbeats 950000

def shearDiracSlash (e k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(e:ℂ), -(k:ℂ); (k:ℂ), -(e:ℂ)]

def shearDiracPseudoscalar : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0,Complex.I;Complex.I,0]

theorem ordered_pseudoscalar_flip (e k m : ℝ) :
    shearDiracPseudoscalar *
      (shearDiracSlash e k - (m:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      shearDiracPseudoscalar =
      shearDiracSlash e k + (m:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [shearDiracSlash,shearDiracPseudoscalar,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
      Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
  all_goals ring

theorem ordered_pseudoscalar_spin_trace (e k e' k' m m' : ℝ)
    (hm : e^2-k^2=m^2) (hm' : e'^2-k'^2=m'^2) :
    (Matrix.trace ((shearDiracSlash e k + (m:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      shearDiracPseudoscalar *
      (shearDiracSlash e' k' - (m':ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      shearDiracPseudoscalar)).re =
    ((e+e')^2-(k+k')^2)-(m-m')^2 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc shearDiracPseudoscalar, ordered_pseudoscalar_flip]
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, shearDiracSlash,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im]
  nlinarith

theorem ordered_dirac_plus_scalar_numerator (e k e' k' m m' w : ℝ)
    (hm : e^2-k^2=m^2) (hm' : e'^2-k'^2=m'^2) :
    w*((Matrix.trace ((shearDiracSlash e k + (m:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      shearDiracPseudoscalar *
      (shearDiracSlash e' k' - (m':ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      shearDiracPseudoscalar)).re + (m-m')^2) =
      w*((e+e')^2-(k+k')^2) := by
  rw [ordered_pseudoscalar_spin_trace e k e' k' m m' hm hm']
  ring

#print axioms ordered_pseudoscalar_spin_trace
#print axioms ordered_dirac_plus_scalar_numerator
end
end SAQG.Full.Dynamics
