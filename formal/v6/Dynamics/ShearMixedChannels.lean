import Dynamics.PairSpectrum
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! §15.5 finite Hermitian channel algebra on the actual two masses.
The microscopic existence of the additional scalar transition is not
inferred from the exact commutator amplitude. -/
namespace SAQG.Full.Dynamics
open Matrix Complex
open scoped ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 370000

variable {ι : Type*} [DecidableEq ι]

def mixedShearWeight (A B : Matrix ι ι ℂ) (i j : ι) : ℝ :=
  (A i j*B j i).re

theorem mixed_shear_positive_aligned_load (A : Matrix ι ι ℂ) (HA : A.PosSemidef)
    (p q : ℝ) (P : 0≤p) (Q : 0≤q) (i j : ι) :
    0≤mixedShearWeight A ((p:ℂ)•A+(q:ℂ)•1) i j := by
  have H (l r : ι) : A r l=star (A l r) := (HA.1.apply r l).symm
  have diag (l : ι) : 0≤(A l l).re := (Complex.nonneg_iff.1 HA.diag_nonneg).1
  have X : (A i j*((p:ℂ)*A j i)).re=p*Complex.normSq (A i j) := by
    rw [H i j]
    simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply,
      zero_mul,add_zero,sub_zero]
    ring
  by_cases e : j=i
  · have Y : ((1:Matrix ι ι ℂ) j i)=1 := by subst j; simp
    unfold mixedShearWeight
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Y,mul_one,mul_add,Complex.add_re,X]
    rw [show (A i j*(q:ℂ)).re=q*(A i i).re by subst j; simp [Complex.mul_re,mul_comm]]
    exact add_nonneg (mul_nonneg P (Complex.normSq_nonneg _)) (mul_nonneg Q (diag i))
  · have Y : ((1:Matrix ι ι ℂ) j i)=0 := Matrix.one_apply_ne e
    unfold mixedShearWeight
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Y,mul_zero,add_zero,X]
    exact mul_nonneg P (Complex.normSq_nonneg _)

def massDiagonal (m : ι→ℝ) : Matrix ι ι ℂ := Matrix.diagonal (fun i => (m i:ℂ))

variable [Fintype ι]

theorem mixed_mass_commutator_entry (m : ι→ℝ) (A : Matrix ι ι ℂ) (i j : ι) :
    (massDiagonal m*A-A*massDiagonal m) i j=(m i-m j:ℝ)*A i j := by
  simp only [massDiagonal,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.ofReal_sub]
  ring

theorem mixed_scalar_amplitude_square (m : ι→ℝ) (A : Matrix ι ι ℂ) (i j : ι) :
    Complex.normSq ((massDiagonal m*A-A*massDiagonal m) i j)=
      (m i-m j)^2*Complex.normSq (A i j) := by
  rw [mixed_mass_commutator_entry,Complex.normSq_mul]
  simp [Complex.normSq_apply,pow_two]

#print axioms mixed_shear_positive_aligned_load
#print axioms mixed_scalar_amplitude_square
end
end SAQG.Full.Dynamics
