import Dynamics.OrderedActualVertex
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.NoncommRing

/-! §18.07 original chiral transfer and its restoring form on a
sign-intertwining actual port. The physical spectral weight that enters
the pair residue is proved separately from the chiral algebra. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
set_option maxHeartbeats 1250000
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def bodyDressedProjection (V : Matrix ι κ ℂ) : Matrix ι ι ℂ := V*Vᴴ

theorem body_dressed_projection_idempotent (V : Matrix ι κ ℂ) (hV : Vᴴ*V=1) :
    bodyDressedProjection V*bodyDressedProjection V=bodyDressedProjection V := by
  unfold bodyDressedProjection
  calc
    _ = V*(Vᴴ*V)*Vᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV,Matrix.mul_one]

theorem body_dressed_projection_hermitian (V : Matrix ι κ ℂ) :
    (bodyDressedProjection V)ᴴ=bodyDressedProjection V := by
  simp [bodyDressedProjection,Matrix.conjTranspose_mul]

theorem actual_body_dressed_projection_sign_commutes (S : Matrix ι ι ℂ)
    (J : Matrix κ κ ℂ) (V : Matrix ι κ ℂ) (hS : Sᴴ=S) (hJ : Jᴴ=J)
    (hV : S*V=V*J) :
    S*bodyDressedProjection V=bodyDressedProjection V*S := by
  have hr : Vᴴ*S=J*Vᴴ := by
    have h := congrArg Matrix.conjTranspose hV
    simpa only [Matrix.conjTranspose_mul,hS,hJ] using h
  unfold bodyDressedProjection
  calc
    _ = (S*V)*Vᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = V*(J*Vᴴ) := by rw [hV,Matrix.mul_assoc]
    _ = _ := by rw [←hr,Matrix.mul_assoc]

def bodyDressedChiralTransfer (D : Matrix ι ι ℂ)
    (V : Matrix ι κ ℂ) (J : Matrix κ κ ℂ) (ε : ℝ) : Matrix ι ι ℂ :=
  D+(Complex.I*Complex.ofReal ε) • (V*J*Vᴴ)

theorem actual_dressed_chiral_factor (D B S : Matrix ι ι ℂ)
    (V : Matrix ι κ ℂ) (J : Matrix κ κ ℂ) (ε : ℝ)
    (hD : D=S*B) (hSV : S*V=V*J) :
    bodyDressedChiralTransfer D V J ε=
      S*(B+(Complex.I*Complex.ofReal ε) • bodyDressedProjection V) := by
  rw [bodyDressedChiralTransfer,hD,Matrix.mul_add,Matrix.mul_smul,bodyDressedProjection,
    ←Matrix.mul_assoc S V,hSV]

theorem actual_dressed_chiral_scalar_restoring_form (D B S : Matrix ι ι ℂ)
    (V : Matrix ι κ ℂ) (J : Matrix κ κ ℂ) (ε : ℝ)
    (hD : D=S*B) (hB : Bᴴ=B) (hS : Sᴴ*S=1) (hSV : S*V=V*J) (hV : Vᴴ*V=1) :
    let P := bodyDressedProjection V
    let M := bodyDressedChiralTransfer D V J ε
    Mᴴ*M=B^2+(Complex.I*Complex.ofReal ε) • (B*P-P*B)+
      Complex.ofReal (ε^2) • P := by
  intro P M
  let z := Complex.I*Complex.ofReal ε
  have hz : star z=-z := by
    simp [z,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
  have zz : z*z=-Complex.ofReal (ε^2) := by
    have hi : Complex.I*Complex.I = -1 := Complex.I_mul_I
    unfold z
    push_cast
    linear_combination (Complex.ofReal ε)^2*hi
  have hP : Pᴴ=P := body_dressed_projection_hermitian V
  have hPP : P*P=P := body_dressed_projection_idempotent V hV
  have hM : M=S*(B+z • P) := actual_dressed_chiral_factor D B S V J ε hD hSV
  rw [hM,Matrix.conjTranspose_mul,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hB,hP,hz]
  rw [show (B+(-z) • P)*Sᴴ*(S*(B+z • P)) =
    (B+(-z) • P)*(Sᴴ*S)*(B+z • P) by simp only [Matrix.mul_assoc],hS,Matrix.mul_one]
  change (B+(-z) • P)*(B+z • P)=B^2+z • (B*P-P*B)+Complex.ofReal (ε^2) • P
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,hPP,smul_smul,
    neg_mul,zz,neg_neg,neg_smul,smul_sub,pow_two]
  abel

theorem actual_dressed_chiral_scalar_positive (D : Matrix ι ι ℂ)
    (V : Matrix ι κ ℂ) (J : Matrix κ κ ℂ) (ε : ℝ) :
    let M := bodyDressedChiralTransfer D V J ε
    (Mᴴ*M).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

end SAQG.Full.Dynamics

namespace SAQG.Full.Dynamics
open Matrix
variable {n : Type*} [Fintype n]

theorem literal_rank_one_pair_weight (v : n→ℝ) (i j : n) :
    (vecMulVec v v i j)^2=v i^2*v j^2 := by simp [Matrix.vecMulVec_apply,mul_pow]

theorem literal_rank_one_pair_propagators_factor (v m : n→ℝ) (k p : ℝ) :
    (∑ i,∑ j, (vecMulVec v v i j)^2/((k+m i^2)*(p+m j^2))) =
      (∑ i, v i^2/(k+m i^2))*(∑ j,v j^2/(p+m j^2)) := by
  simp_rw [literal_rank_one_pair_weight,div_mul_eq_div_div_swap]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

#print axioms body_dressed_projection_idempotent
#print axioms actual_body_dressed_projection_sign_commutes
#print axioms actual_dressed_chiral_scalar_restoring_form
#print axioms actual_dressed_chiral_scalar_positive
#print axioms literal_rank_one_pair_propagators_factor
end SAQG.Full.Dynamics
