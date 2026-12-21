import Quantum.ResponseCalculus
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NoncommRing

open scoped BigOperators Matrix Kronecker
open Matrix
namespace SAQG.Quantum

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The first-order mass on the original canonical support, before any
spectral coordinate change. The rank-one insertion is on the same port
for all three signed loads. -/
def tensorMass {K : Type*} [CommRing K] (H : Matrix ι ι K) (e : ι → K)
    (x a b : K) : Matrix (ι × Copy) (ι × Copy) K :=
  (H ⊗ₖ G0) + (vecMulVec e e ⊗ₖ Gr x a b)

theorem contact_insert_eq_kronecker {K : Type*} [Field K] (e : ι → K)
    (Q : Matrix Copy Copy K) :
    contactEmbed e * Q * (contactEmbed e)ᵀ = vecMulVec e e ⊗ₖ Q := by
  have hm (i : ι) (c d : Copy) :
      (contactEmbed e * Q) (i,c) d = e i*Q c d := by
    rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · simp [contactEmbed]
    · intro c' _ hn; simp [contactEmbed, Ne.symm hn]
    · simp
  ext ⟨i,c⟩ ⟨j,d⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single d]
  · simp [hm, contactEmbed, Matrix.vecMulVec_apply, Matrix.kronecker_apply]; ring
  · intro d' _ hn; simp [contactEmbed, Ne.symm hn]
  · simp

theorem massAt_eq_tensor {K : Type*} [Field K] (h e : ι → K) (x a b : K) :
    massAt h e x a b 0 = tensorMass (diagonal h) e x a b := by
  unfold massAt tensorMass
  rw [contact_insert_eq_kronecker]
  simp [freeAt, G0, Matrix.diagonal_kronecker_diagonal]

theorem G0_sq {K : Type*} [CommRing K] :
    (G0 : Matrix Copy Copy K)^2 = 1 := by
  rw [pow_two,G0,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr
  funext c
  cases c <;> simp [grading]

theorem Gr_sq {K : Type*} [CommRing K] (x a b : K) :
    Gr x a b ^ 2 = signedNormSq x a b • (1 : Matrix Copy Copy K) := by
  rw [pow_two,Gr,Matrix.fromBlocks_multiply]
  simp [qblock_mul_transpose,qblock_transpose_mul]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

theorem G0_Gr_anticommute {K : Type*} [CommRing K] (x a b : K) :
    G0 * Gr x a b = -(Gr x a b * G0) := by
  ext i j
  cases i <;> cases j <;>
    simp [G0, Gr, grading, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem rankOne_projector {K : Type*} [CommRing K] (e : ι → K)
    (he : ∑ i, e i^2 = 1) : (vecMulVec e e)^2 = vecMulVec e e := by
  have h : e ⬝ᵥ e = 1 := by simpa [dotProduct, pow_two] using he
  rw [pow_two,Matrix.vecMulVec_mul_vecMulVec,h,one_smul]

/-- Equation org:mass in original (not diagonal) support coordinates. -/
theorem tensorMass_square {K : Type*} [CommRing K] (H : Matrix ι ι K) (e : ι → K)
    (he : ∑ i, e i^2 = 1) (x a b : K) :
    let P := vecMulVec e e
    tensorMass H e x a b ^ 2 =
      ((H^2 + signedNormSq x a b • P) ⊗ₖ (1 : Matrix Copy Copy K)) +
        ((H*P-P*H) ⊗ₖ (G0*Gr x a b)) := by
  dsimp
  rw [tensorMass,pow_two, add_mul,mul_add,mul_add, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  rw [← pow_two H, ← pow_two (G0 : Matrix Copy Copy K), G0_sq,
    ← pow_two (Gr x a b), Gr_sq, ← pow_two (vecMulVec e e), rankOne_projector e he]
  have hneg : Gr x a b * G0 = -(G0*Gr x a b) := by rw [G0_Gr_anticommute,neg_neg]
  rw [hneg]
  ext ⟨i,c⟩ ⟨j,d⟩
  simp only [Matrix.kronecker_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

theorem transpose_star_real (U : Matrix ι ι ℝ) : Uᵀ = star U := by
  ext i j
  simp

theorem unit_support_column_roundtrip (U : Matrix ι ι ℝ) (hU : U*Uᵀ = 1)
    (e : ι → ℝ) (he : ∑ i, e i^2 = 1) :
    ∑ i, (Uᵀ *ᵥ e) i ^ 2 = 1 := by
  have h : e ⬝ᵥ e = 1 := by simpa [dotProduct, pow_two] using he
  change (∑ i, (Uᵀ *ᵥ e) i^2) = _
  calc
    (∑ i, (Uᵀ *ᵥ e) i^2) = (Uᵀ *ᵥ e) ⬝ᵥ (Uᵀ *ᵥ e) := by simp [dotProduct,pow_two]
    _ = e ⬝ᵥ U *ᵥ (Uᵀ *ᵥ e) := by rw [Matrix.dotProduct_transpose_mulVec]
    _ = 1 := by rw [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec,h]

/-- The data required by Response really exist for every finite positive
symmetric support; the eigenvalues and weights cannot be selected to fit
a response curve. -/
noncomputable def SpectralPort.fromSupport (H : Matrix ι ι ℝ) (hH : H.PosDef)
    (e : ι → ℝ) (he : ∑ i, e i^2 = 1) : SpectralPort ι :=
  let U : Matrix ι ι ℝ := hH.isHermitian.eigenvectorUnitary
  ⟨hH.isHermitian.eigenvalues, Uᵀ *ᵥ e, hH.eigenvalues_pos,
    unit_support_column_roundtrip U (by
      rw [transpose_star_real]
      exact Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary) e he⟩

theorem rank_one_in_frame {K : Type*} [CommRing K] (U : Matrix ι ι K) (e : ι → K) :
    Uᵀ * vecMulVec e e * U = vecMulVec (Uᵀ *ᵥ e) (Uᵀ *ᵥ e) := by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.mulVec_transpose]

theorem tensorMass_change_frame {K : Type*} [CommRing K]
    (H U : Matrix ι ι K) (e : ι → K) (x a b : K) :
    (Uᵀ ⊗ₖ (1 : Matrix Copy Copy K)) * tensorMass H e x a b * (U ⊗ₖ 1) =
      tensorMass (Uᵀ*H*U) (Uᵀ *ᵥ e) x a b := by
  simp only [tensorMass, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, rank_one_in_frame]

theorem support_orthonormal_diagonalization (H : Matrix ι ι ℝ) (hH : H.PosDef) :
    let U : Matrix ι ι ℝ := hH.isHermitian.eigenvectorUnitary
    Uᵀ*H*U = diagonal hH.isHermitian.eigenvalues := by
  dsimp
  rw [transpose_star_real]
  have h := hH.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  simpa [Unitary.conjStarAlgAut_apply] using h

theorem measured_support_mass_in_frame (H : Matrix ι ι ℝ) (hH : H.PosDef)
    (e : ι → ℝ) (he : ∑ i, e i^2 = 1) (x a b : ℝ) :
    let U : Matrix ι ι ℝ := hH.isHermitian.eigenvectorUnitary
    let s := SpectralPort.fromSupport H hH e he
    (Uᵀ ⊗ₖ (1 : Matrix Copy Copy ℝ)) * tensorMass H e x a b * (U ⊗ₖ 1) =
      massAt s.mass s.column x a b 0 := by
  dsimp
  rw [tensorMass_change_frame, support_orthonormal_diagonalization H hH,
    massAt_eq_tensor]
  rfl

end SAQG.Quantum
