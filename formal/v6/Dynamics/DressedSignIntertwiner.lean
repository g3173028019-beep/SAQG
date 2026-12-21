import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! §18 selection of the actual body sign and incident sign.
The lemmas do not assume or assert the frequency-resolved isometry. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def sameSignInput (S : Matrix ι ι ℝ) (E : Matrix ι κ ℝ) (J : Matrix κ κ ℝ) : Matrix ι κ ℝ :=
  (1/2:ℝ) • (E+S*E*J)

theorem sameSignInput_projects_agreeing_signs (S : Matrix ι ι ℝ)
    (E : Matrix ι κ ℝ) (J : Matrix κ κ ℝ) :
    sameSignInput S E J =
     (((1/2:ℝ) • (1+S))*E)*((1/2:ℝ) • (1+J))+
     (((1/2:ℝ) • (1-S))*E)*((1/2:ℝ) • (1-J)) := by
  simp only [sameSignInput,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
  module

theorem dressedSign_intertwines (S R : Matrix ι ι ℝ) (E : Matrix ι κ ℝ)
    (J : Matrix κ κ ℝ) (hS : S*S=1) (hJ : J*J=1) (hSR : S*R=R*S) :
    S*(R*sameSignInput S E J) = (R*sameSignInput S E J)*J := by
  unfold sameSignInput
  simp only [Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  have hInner : S*(E+S*E*J) = (E+S*E*J)*J := by
    calc
      _ = S*E+((S*S)*E)*J := by simp only [Matrix.mul_add,Matrix.mul_assoc]
      _ = (E+S*E*J)*J := by
        rw [hS,Matrix.one_mul,Matrix.add_mul,Matrix.mul_assoc (S*E) J J,hJ,
          Matrix.mul_one,add_comm]
  calc
    S*(R*(E+S*E*J)) = R*(S*(E+S*E*J)) := by
      simpa only [Matrix.mul_assoc] using congrArg (fun T : Matrix ι ι ℝ => T*(E+S*E*J)) hSR
    _ = (R*(E+S*E*J))*J := by rw [hInner]; exact (Matrix.mul_assoc _ _ _).symm

#print axioms sameSignInput_projects_agreeing_signs
#print axioms dressedSign_intertwines
end SAQG.Full.Dynamics
