import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Foundation.Microgeometry
import Quantum.EndpointMass

/-!
# Supported first-order mass and its exact finite determinant

This uses the real octet of main.tex (org:clifford) and the measured support
in its real orthonormal spectral frame. The complex scalar is an auxiliary
frequency; the three signed displacements remain separate model parameters.
-/

open Matrix
open scoped BigOperators
namespace SAQG.Quantum

abbrev Half := Fin 4
abbrev Copy := Half ⊕ Half

/-- Left multiplication by the signed real quaternion rₓ+rₐ i+rᵦ j. -/
def qblock {K : Type*} [Ring K] (x a b : K) : Matrix Half Half K :=
  !![x, -a, -b, 0;
     a, x, 0, b;
     b, 0, x, -a;
     0, -b, a, x]

def signedNormSq {K : Type*} [Semiring K] (x a b : K) : K := x^2+a^2+b^2

theorem qblock_transpose_mul {K : Type*} [CommRing K] (x a b : K) :
    (qblock x a b)ᵀ * qblock x a b =
      signedNormSq x a b • (1 : Matrix Half Half K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qblock, Matrix.mul_apply, Fin.sum_univ_succ, signedNormSq] <;>
    ring

theorem qblock_mul_transpose {K : Type*} [CommRing K] (x a b : K) :
    qblock x a b * (qblock x a b)ᵀ =
      signedNormSq x a b • (1 : Matrix Half Half K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qblock, Matrix.mul_apply, Fin.sum_univ_succ, signedNormSq] <;>
    ring

def grading {K : Type*} [Ring K] : Copy → K
  | Sum.inl _ => 1
  | Sum.inr _ => -1

def G0 {K : Type*} [Ring K] : Matrix Copy Copy K :=
  diagonal grading

def Gr {K : Type*} [Ring K] (x a b : K) : Matrix Copy Copy K :=
  fromBlocks 0 (qblock x a b) (qblock x a b)ᵀ 0

theorem octet_compression_det {K : Type*} [CommRing K] (x a b u v : K) :
    (1 + diagonal (Sum.elim (fun _ : Half => u) (fun _ : Half => v)) *
      Gr x a b).det = (1 - u*v*signedNormSq x a b)^4 := by
  have h : 1 + diagonal (Sum.elim (fun _ : Half => u) (fun _ : Half => v)) *
      Gr x a b = fromBlocks (1 : Matrix Half Half K) (u • qblock x a b)
        (v • (qblock x a b)ᵀ) 1 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [Gr, Matrix.diagonal_mul, Matrix.one_apply, Matrix.add_apply]
  rw [h, Matrix.det_fromBlocks_one₂₂, Matrix.smul_mul, Matrix.mul_smul,
    qblock_mul_transpose]
  have hs : 1 - u • v • signedNormSq x a b • (1 : Matrix Half Half K) =
      diagonal (fun _ => 1-u*v*signedNormSq x a b) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, hij, mul_assoc]
  rw [hs, Matrix.det_diagonal]
  simp

section Support
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Field K]

/-- Measured unloaded positive matrix in its diagonal support frame, shifted
by an auxiliary frequency. The frequency shift acts on all particles. -/
def freeAt (h : ι → K) (z : K) : Matrix (ι × Copy) (ι × Copy) K :=
  diagonal fun p => h p.1 * grading p.2 + z

/-- The contact insertion touches one direction of the support, not one
of the four real copy channels. -/
def contactEmbed (e : ι → K) : Matrix (ι × Copy) Copy K :=
  fun p c => if p.2 = c then e p.1 else 0

def massAt (h e : ι → K) (x a b z : K) : Matrix (ι × Copy) (ι × Copy) K :=
  freeAt h z + (contactEmbed e * Gr x a b) * (contactEmbed e)ᵀ

def compression (h e : ι → K) (z : K) (c : Copy) : K :=
  ∑ i, e i ^ 2/(h i * grading c + z)

theorem compressed_port (h e : ι → K) (z : K) :
    (contactEmbed e)ᵀ * diagonal (fun p : ι × Copy => (h p.1 * grading p.2 + z)⁻¹) *
      contactEmbed e = diagonal (compression h e z) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, contactEmbed,
    Matrix.diagonal_apply, Fintype.sum_prod_type, compression, div_eq_mul_inv]
  by_cases ij : i = j
  · subst j
    simp only [ite_eq_left]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single i]
    · simp [pow_two]; ring
    · intro c _ hc
      simp [hc]
    · simp
  · simp only [ij, ite_false]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : c = i
    · subst c
      simp [ij]
    · simp [hc]

theorem freeAt_inv (h : ι → K) (z : K)
    (hnz : ∀ (i : ι) (c : Copy), h i * grading c + z ≠ 0) :
    (freeAt h z)⁻¹ = diagonal (fun p : ι × Copy => (h p.1 * grading p.2 + z)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  simp [freeAt, Matrix.diagonal_mul_diagonal, hnz, Matrix.diagonal_one]

def returnPlus (h e : ι → K) (z : K) : K := ∑ i, e i ^ 2/(h i + z)
def returnMinus (h e : ι → K) (z : K) : K := ∑ i, e i ^ 2/(-h i + z)

theorem finite_support_det_shift (h e : ι → K) (x a b z : K)
    (hnz : ∀ (i : ι) (c : Copy), h i * grading c + z ≠ 0) :
    (massAt h e x a b z).det =
      (freeAt h z).det * (1-returnPlus h e z*returnMinus h e z*signedNormSq x a b)^4 := by
  have hdet : IsUnit (freeAt h z).det := by
    rw [freeAt, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun p _ => hnz p.1 p.2))
  rw [massAt, Matrix.det_add_mul _ _ hdet, ← Matrix.mul_assoc, freeAt_inv h z hnz,
    compressed_port]
  have hbranch : compression h e z =
      Sum.elim (fun _ : Half => returnPlus h e z) (fun _ : Half => returnMinus h e z) := by
    funext c
    cases c <;> simp [compression, grading, returnPlus, returnMinus]
  rw [hbranch, octet_compression_det]

theorem massAt_add (h e : ι → K) (x a b z : K) :
    massAt h e x a b z = massAt h e x a b 0 + z • 1 := by
  have hfree : freeAt h z = freeAt h 0 + z • 1 := by
    ext i j
    by_cases ij : i = j <;>
      simp [freeAt, Matrix.diagonal_apply, Matrix.one_apply, ij]
  simp [massAt, hfree]; abel

theorem massAt_zero_load (h e : ι → K) (z : K) :
    massAt h e 0 0 0 z = freeAt h z := by
  have hx : qblock (0 : K) 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [qblock]
  have hgr : Gr (0 : K) 0 0 = 0 := by simp [Gr, hx]
  simp [massAt, hgr]

/-- The determinant at arbitrary opposite shifts (before fixing z=i√λ).
The model may have any finite number of support modes. -/
theorem finite_support_det_square (h e : ι → K) (x a b z : K)
    (hz : ∀ (i : ι) (c : Copy), h i * grading c + z ≠ 0)
    (hmz : ∀ (i : ι) (c : Copy), h i * grading c + (-z) ≠ 0) :
    (massAt h e x a b 0 ^ 2 - (z^2) • 1).det =
      (freeAt h 0 ^ 2 - (z^2) • 1).det *
        (1-returnPlus h e z*returnMinus h e z*signedNormSq x a b)^8 := by
  have hfactor (A : Matrix (ι × Copy) (ι × Copy) K) :
      (A + z • 1) * (A + (-z) • 1) = A^2 - (z^2) • 1 := by
    simp [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
    abel
  have hp : (massAt h e x a b 0 ^ 2 - (z^2) • 1).det =
      (massAt h e x a b z).det * (massAt h e x a b (-z)).det := by
    rw [massAt_add h e x a b z, massAt_add h e x a b (-z), ← Matrix.det_mul, hfactor]
  have h0 : (freeAt h 0 ^ 2 - (z^2) • 1).det =
      (freeAt h z).det * (freeAt h (-z)).det := by
    have hout : (massAt h e 0 0 0 0 ^ 2 - (z^2) • 1).det =
        (massAt h e 0 0 0 z).det * (massAt h e 0 0 0 (-z)).det := by
      rw [massAt_add h e 0 0 0 z, massAt_add h e 0 0 0 (-z), ← Matrix.det_mul, hfactor]
    rw [massAt_zero_load h e 0, massAt_zero_load h e z, massAt_zero_load h e (-z)] at hout
    exact hout
  have hplus : returnPlus h e (-z) = -returnMinus h e z := by
    rw [returnPlus, returnMinus, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show h i + -z = -(-h i + z) by ring, div_neg]
  have hminus : returnMinus h e (-z) = -returnPlus h e z := by
    rw [returnPlus, returnMinus, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show -h i + -z = -(h i + z) by ring, div_neg]
  rw [hp, finite_support_det_shift h e x a b z hz,
    finite_support_det_shift h e x a b (-z) hmz, h0, hplus, hminus]
  ring

end Support
end SAQG.Quantum
