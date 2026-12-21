import Dynamics.LoadedSecular
import Mathlib.LinearAlgebra.Matrix.Vec

/-! Exact finite internal tensor realization of Eq. pole:record.
The product labels are internal; interpolation and uniform sharing
are explicit physical choices, not consequences of the original port. -/
namespace SAQG.Full.Dynamics.Section16PoleTensor
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular Matrix
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def tensorVector (u v : ι→ℝ) : (ι×ι)→ℝ := Matrix.vec (vecMulVec v u)

def recordMatrix (S : SpectralPort ι) (c θ : ℝ) : Matrix (ι×ι) (ι×ι) ℝ :=
  (1-θ) • (loadedSquaredMass S c ⊗ₖ (1 : Matrix ι ι ℝ)) +
  θ • ((1 : Matrix ι ι ℝ) ⊗ₖ loadedSquaredMass S c)

private theorem loaded_eigenVector (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) (i : ι) :
    loadedSquaredMass S c *ᵥ eigenVec S c hc i =
    ((loadedPort S c hc).mass i) • eigenVec S c hc i := by
  unfold eigenVec
  rw [Matrix.IsHermitian.eigenvectorUnitary_col_eq]
  exact (loaded_posDef S c hc).isHermitian.mulVec_eigenvectorBasis i

omit [DecidableEq ι] in
theorem tensor_dot (u v w z : ι→ℝ) :
    tensorVector u v ⬝ᵥ tensorVector w z = (u ⬝ᵥ w)*(v ⬝ᵥ z) := by
  simp only [dotProduct,tensorVector,Matrix.vec,Matrix.vecMulVec_apply,Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem record_eigenvector (S : SpectralPort ι) (c θ : ℝ) (hc : 0≤c) (i j : ι) :
    recordMatrix S c θ *ᵥ tensorVector (eigenVec S c hc i) (eigenVec S c hc j) =
    mix θ ((loadedPort S c hc).mass i) ((loadedPort S c hc).mass j) •
      tensorVector (eigenVec S c hc i) (eigenVec S c hc j) := by
  let u := eigenVec S c hc i
  let v := eigenVec S c hc j
  let B := loadedSquaredMass S c
  let P := loadedPort S c hc
  have hi : B *ᵥ u=P.mass i • u := loaded_eigenVector S c hc i
  have hj : B *ᵥ v=P.mass j • v := loaded_eigenVector S c hc j
  have h₁ : (B ⊗ₖ (1:Matrix ι ι ℝ)) *ᵥ tensorVector u v = P.mass i • tensorVector u v := by
    unfold tensorVector
    rw [kronecker_mulVec_vec,Matrix.one_mul,vecMulVec_mul,vecMul_transpose,hi,vecMulVec_smul]
    rfl
  have h₂ : ((1:Matrix ι ι ℝ) ⊗ₖ B) *ᵥ tensorVector u v = P.mass j • tensorVector u v := by
    unfold tensorVector
    rw [kronecker_mulVec_vec,transpose_one,Matrix.mul_one,mul_vecMulVec,hj,smul_vecMulVec]
    rfl
  change ((1-θ) • (B ⊗ₖ (1:Matrix ι ι ℝ))+θ • ((1:Matrix ι ι ℝ) ⊗ₖ B)) *ᵥ
    tensorVector u v=mix θ (P.mass i) (P.mass j) • tensorVector u v
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,h₁,h₂,smul_smul,smul_smul,← add_smul]
  rfl

theorem tensor_eigenvectors_orthonormal (S : SpectralPort ι) (c : ℝ) (hc : 0≤c)
    (i j k l : ι) :
    tensorVector (eigenVec S c hc i) (eigenVec S c hc j) ⬝ᵥ
      tensorVector (eigenVec S c hc k) (eigenVec S c hc l) =
      if (i,j)=(k,l) then 1 else 0 := by
  rw [tensor_dot,eigenVec_orthogonal,eigenVec_orthogonal]
  by_cases hi : i=k <;> by_cases hj : j=l <;> simp [hi,hj]

theorem tensor_actual_contact_weight (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) (i j : ι) :
    (tensorVector (spectralColumn S) (spectralColumn S) ⬝ᵥ
       tensorVector (eigenVec S c hc i) (eigenVec S c hc j))^2 = loadedPairWeight S c hc i j := by
  rw [tensor_dot,mul_pow]
  unfold loadedPairWeight
  rw [loaded_weight_overlap S c hc i,loaded_weight_overlap S c hc j]

/-- A concrete diagnostic showing why the collective square-gap
threshold is not the independently moving constituent threshold. -/
theorem midpoint_collective_threshold_ne_free (A B : ℝ) (hA : 0≤A) (hB : 0≤B) (h : A≠B) :
    (Real.sqrt A+Real.sqrt B)^2 < 4*mix (1/2) A B := by
  have hn : Real.sqrt A≠Real.sqrt B := fun he=>h (by
    rw [← Real.sq_sqrt hA,← Real.sq_sqrt hB,he])
  unfold mix
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),Real.sq_sqrt hA,Real.sq_sqrt hB]

#print axioms record_eigenvector
#print axioms tensor_eigenvectors_orthonormal
#print axioms tensor_actual_contact_weight
#print axioms midpoint_collective_threshold_ne_free
end
end SAQG.Full.Dynamics.Section16PoleTensor
