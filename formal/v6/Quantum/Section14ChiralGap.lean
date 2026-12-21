import Quantum.Section14Vertex
import Mathlib.Data.Matrix.Block

/-! The §14 mass amplitude belongs to one actual Dirac triplet.
Its reverse block is the adjoint. The square of the full
left/right Hermitian matrix is m² on every internal slot. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix
namespace SAQG.Quantum

noncomputable def section14ChiralMass (a b m L : ℝ) (H : Matrix Triplet Triplet ℝ) :
    Matrix (Sum Triplet Triplet) (Sum Triplet Triplet) ℂ :=
  let V := m • tripletU a b m L H
  Matrix.fromBlocks 0 V Vᴴ 0

theorem section14ChiralMass_isHermitian (a b m L : ℝ) (H : Matrix Triplet Triplet ℝ) :
    (section14ChiralMass a b m L H).IsHermitian := by
  change (section14ChiralMass a b m L H)ᴴ = section14ChiralMass a b m L H
  simp only [section14ChiralMass,Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero,Matrix.conjTranspose_conjTranspose]

theorem section14ChiralMass_actual_commonGap (a b m L : ℝ) (H : Matrix Triplet Triplet ℝ)
    (hH : H.IsHermitian) :
    let K := section14ChiralMass a b m L H
    K*K = m^2 • (1 : Matrix (Sum Triplet Triplet) (Sum Triplet Triplet) ℂ) := by
  let U := tripletU a b m L H
  let V := m • U
  have hSU : U ∈ Matrix.specialUnitaryGroup Triplet ℂ := tripletU_is_special_unitary a b m L H hH
  have hU := (Matrix.mem_specialUnitaryGroup_iff.mp hSU).1
  have h₁ : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h₂ : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hV : Vᴴ=m • Uᴴ := by simp [V,Matrix.conjTranspose_smul]
  have hL : V*Vᴴ = m^2 • (1:Matrix Triplet Triplet ℂ) := by
    rw [hV]
    change (m • U)*(m • Uᴴ) = _
    rw [Matrix.smul_mul,Matrix.mul_smul,h₁,smul_smul,← pow_two]
  have hR : Vᴴ*V = m^2 • (1:Matrix Triplet Triplet ℂ) := by
    rw [hV]
    change (m • Uᴴ)*(m • U) = _
    rw [Matrix.smul_mul,Matrix.mul_smul,h₂,smul_smul,← pow_two]
  change Matrix.fromBlocks 0 V Vᴴ 0 * Matrix.fromBlocks 0 V Vᴴ 0 = _
  rw [Matrix.fromBlocks_multiply]
  simp only [zero_mul,mul_zero,zero_add,add_zero,hL,hR]
  have hh := Matrix.fromBlocks_smul (m^2) (1:Matrix Triplet Triplet ℂ)
    (0:Matrix Triplet Triplet ℂ) (0:Matrix Triplet Triplet ℂ) (1:Matrix Triplet Triplet ℂ)
  rw [Matrix.fromBlocks_one] at hh
  simpa only [smul_zero] using hh.symm

#print axioms section14ChiralMass_isHermitian
#print axioms section14ChiralMass_actual_commonGap
end SAQG.Quantum
