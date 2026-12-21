import Gravity.MaterialCKActualComputedAmplitudeLimit
/-! §9, lines 2745–2770. Invert only the regular spatial block, after
extracting the actual mixed time coefficients. The order of the six
components agrees with Quantum.MaterialRankClosure.actualResponse.
No inverse of the singular quiet nine-row matrix is used. -/
open Matrix Filter Set
open scoped BigOperators Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 2800
set_option autoImplicit false

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev M6 := Matrix (Fin 6) (Fin 6) ℝ
abbrev Normals := Fin 6 → Mat4
abbrev Time := Fin 3 → ℝ
abbrev Space := Fin 6 → ℝ

def pack (w : Fin 9 → ℝ) : Space := ![w 3, w 8, w 5, w 7, w 6, w 4]

def assemble (t : Time) (s : Space) : Mat4 :=
  !![1, t 0, t 1, t 2;
     t 0, s 0, s 5/2, s 2/2;
     t 1, s 5/2, s 4, s 3/2;
     t 2, s 2/2, s 3/2, s 1]

def six (A : Normals) : M6 :=
  Matrix.of fun i j =>
    (![A j 1 1, A j 3 3, A j 1 3, A j 2 3, A j 2 2, A j 1 2] : Fin 6 → ℝ) i

def rhs (A : Normals) (t : Time) : Space :=
  fun j => -(A j 0 0 + 2 * t 0 * A j 0 1 + 2 * t 1 * A j 0 2 + 2 * t 2 * A j 0 3)

def recover (A : Normals) (t : Time) : Mat4 :=
  assemble t (rhs A t ᵥ* (six A)⁻¹)

theorem decode (w : Fin 9 → ℝ) :
    assemble (actualSourceMixedTimeCoefficients (materialNineSymmetricCoefficients w))
      (pack w) = materialNineSymmetricCoefficients w := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem contraction (A : Mat4) (w : Fin 9 → ℝ)
    (h : (w ⬝ᵥ materialNineExtract A) = -A 0 0) :
    pack w ⬝ᵥ (![A 1 1, A 3 3, A 1 3, A 2 3, A 2 2, A 1 2] : Fin 6 → ℝ) =
    -(A 0 0 + 2 * (w 0 / 2) * A 0 1 + 2 * (w 1 / 2) * A 0 2 + 2 * (w 2 / 2) * A 0 3) := by
  simp [dotProduct,Fin.sum_univ_succ,pack,materialNineExtract,materialNineMetricPair] at *
  linarith

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def physical (κ : ℝ) (F : H → Laboratory) (U Ui : H → M3) (q : H) (d : Fin 4 → H)
    (N : Fin 9 → Tangent) : Normals :=
  fun j => actualMaterialNormalTensor κ F U Ui q d (N (Fin.castAdd 3 j))


private theorem undo {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (ha : A.det ≠ 0) : (-(r ᵥ* A⁻¹)) ᵥ* A = -r := by
  rw [neg_vecMul,vecMul_vecMul,nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha), vecMul_one]

private theorem solve_old (C : Fin 9 → ℝ) (A : Normals)
    (ha : (six A).det ≠ 0)
    (h : ∀ j, C ⬝ᵥ materialNineExtract (A j) = -A j 0 0) :
    materialNineSymmetricCoefficients C =
      recover A (actualSourceMixedTimeCoefficients (materialNineSymmetricCoefficients C)) := by
  let t := actualSourceMixedTimeCoefficients (materialNineSymmetricCoefficients C)
  have hp : pack C ᵥ* six A = rhs A t := by
    funext j
    exact contraction (A j) C (h j)
  have ep : rhs A t ᵥ* (six A)⁻¹ = pack C := by
    rw [←hp,vecMul_vecMul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha), vecMul_one]
  exact ((congrArg (assemble t) ep).trans (decode C)).symm
theorem physical_readback
    (κ : ℝ) (F : H → Laboratory) (U Ui : H → M3) (q : H) (d : Fin 4 → H)
    (N : Fin 9 → Tangent)
    (hr : (actualMaterialNineNormalMatrix κ F U Ui q d N).det ≠ 0)
    (hs : (six (physical κ F U Ui q d N)).det ≠ 0) :
    actualMaterialMissingArray κ F U Ui q d N =
      recover (physical κ F U Ui q d N)
        (actualSourceMixedTimeCoefficients (actualMaterialMissingArray κ F U Ui q d N)) := by
  let w := actualMaterialMissingWeights κ F U Ui q d N
  have ew := undo (actualMaterialNineNormalMatrix κ F U Ui q d N)
    (fun i => actualMaterialNormalTensor κ F U Ui q d (N i) 0 0) hr
  refine solve_old w (physical κ F U Ui q d N) hs ?_
  intro j
  exact congrFun ew (Fin.castAdd 3 j)

#print axioms physical_readback
end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
