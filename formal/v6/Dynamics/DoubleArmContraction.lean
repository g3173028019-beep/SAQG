import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pure finite real matrix step behind §22 ordered coherent reserve.
The same Schwinger coordinate and diagonal square-root guide factor
instantiate this result. Contractivity transfers to its transpose,
using a single squared norm, not a commuting assumption. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm

variable {ι : Type*} [Fintype ι]

def quadraticMass (v : ι→ℝ) : ℝ := v ⬝ᵥ v

def quadraticEnergy (A : Matrix ι ι ℝ) (v : ι→ℝ) : ℝ := v ⬝ᵥ (A *ᵥ v)

theorem quadraticMass_nonneg (v : ι→ℝ) : 0≤quadraticMass v := by
  unfold quadraticMass dotProduct
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem finite_transpose_contraction (V : Matrix ι ι ℝ)
    (hV : ∀ v, quadraticMass (V *ᵥ v)≤quadraticMass v) (u : ι→ℝ) :
    quadraticMass (Vᵀ *ᵥ u)≤quadraticMass u := by
  let v := Vᵀ *ᵥ u
  let w := V *ᵥ v
  have hc : u ⬝ᵥ w = v ⬝ᵥ v := (Matrix.dotProduct_transpose_mulVec V v u).symm
  have hNon := quadraticMass_nonneg (u-w)
  have H : quadraticMass (u-w)=quadraticMass u+quadraticMass w-2*quadraticMass v := by
    unfold quadraticMass
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm w u,hc]
    ring
  rw [H] at hNon
  have hW : quadraticMass w≤quadraticMass v := hV v
  change quadraticMass v≤quadraticMass u
  linarith

/-- Positivity of the reversed ordering uses the exact transposed
product. In particular, no diagonalization of the pair is assumed. -/
theorem ordered_sandwich_from_contraction (X D : Matrix ι ι ℝ) (hX : Xᵀ=X) (hD : Dᵀ=D)
    (hC : ∀ v, quadraticMass ((X*D) *ᵥ v)≤quadraticMass v) (u : ι→ℝ) :
    0≤quadraticEnergy (X*(D*D)*X) u ∧
      quadraticEnergy (X*(D*D)*X) u≤quadraticMass u := by
  have hCt := finite_transpose_contraction (X*D) hC u
  rw [Matrix.transpose_mul,hD,hX,← Matrix.mulVec_mulVec] at hCt
  let w := X *ᵥ u
  have hEn : quadraticEnergy (X*(D*D)*X) u=quadraticMass (D *ᵥ w) := by
    unfold quadraticEnergy
    rw [← Matrix.mulVec_mulVec u (X*(D*D)) X,
      ← Matrix.mulVec_mulVec w X (D*D),← Matrix.mulVec_mulVec w D D]
    have H₁ := Matrix.dotProduct_transpose_mulVec X u (D *ᵥ (D *ᵥ w))
    have H₂ := Matrix.dotProduct_transpose_mulVec D w (D *ᵥ w)
    rw [hX] at H₁
    rw [hD] at H₂
    calc
      _ = (D *ᵥ (D *ᵥ w)) ⬝ᵥ w := H₁
      _ = w ⬝ᵥ (D *ᵥ (D *ᵥ w)) := dotProduct_comm _ _
      _ = quadraticMass (D *ᵥ w) := H₂
  rw [hEn]
  exact ⟨quadraticMass_nonneg _,hCt⟩

#print axioms finite_transpose_contraction
#print axioms ordered_sandwich_from_contraction
end SAQG.Full.Dynamics.DoubleArm
