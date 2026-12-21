import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-! §5.4–5.5: identities for the actual finite real symmetric positive
support resolvent, all in the original support coordinates. -/
namespace SAQG.Quantum.Section05
open Matrix
open scoped Matrix
noncomputable section
set_option maxHeartbeats 560000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def squaredSupport (L : Matrix ι ι ℝ) (lam : ℝ) : Matrix ι ι ℝ := L^2+lam • 1

theorem actual_squared_support_posDef (L : Matrix ι ι ℝ) (PL : L.PosDef)
    (lam : ℝ) (lam0 : 0≤lam) : (squaredSupport L lam).PosDef := by
  have P : (Lᴴ*L).PosDef := PosDef.conjTranspose_mul_self L PL.mulVec_injective
  rw [PL.isHermitian.eq,← pow_two] at P
  exact P.add_posSemidef ((Matrix.PosSemidef.one : (1:Matrix ι ι ℝ).PosSemidef).smul lam0)

def shiftedSupport (L : Matrix ι ι ℝ) (k : ℝ) : Matrix ι ι ℂ :=
  L.map Complex.ofRealHom + ((k:ℂ)*Complex.I) • 1

private theorem map_squaredSupport (L : Matrix ι ι ℝ) (lam : ℝ) :
    (squaredSupport L lam).map Complex.ofRealHom=(L.map Complex.ofRealHom)^2+(lam:ℂ) • 1 := by
  change Complex.ofRealHom.mapMatrix (L^2+lam • (1:Matrix ι ι ℝ))=_
  rw [map_add,map_pow]
  congr 1
  ext i j
  by_cases E : i=j <;> simp [E]

private theorem opposite_shift_product (L : Matrix ι ι ℝ) (k : ℝ) :
    shiftedSupport L k * (L.map Complex.ofRealHom-((k:ℂ)*Complex.I) • 1)=
      (squaredSupport L (k^2)).map Complex.ofRealHom := by
  rw [map_squaredSupport,shiftedSupport]
  let M := L.map Complex.ofRealHom
  let j : ℂ := (k:ℂ)*Complex.I
  have j2 : -(j*j)=((k^2:ℝ):ℂ) := by
    unfold j
    rw [show (k:ℂ)*Complex.I*((k:ℂ)*Complex.I)=(k:ℂ)^2*(Complex.I*Complex.I) by ring,
      Complex.I_mul_I]
    simp
  change (M+j • 1)*(M-j • 1)=M^2+((k^2:ℝ):ℂ) • 1
  rw [← j2]
  simp only [pow_two,add_mul,mul_sub,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,
    Matrix.mul_one]
  module

/-- This is the actual `(H+ik)⁻¹` at every real frequency, obtained by
multiplying opposite shifts, not a representation defined by the RHS. -/
theorem actual_shifted_support_inverse (L : Matrix ι ι ℝ) (PL : L.PosDef) (k : ℝ) :
    (shiftedSupport L k)⁻¹=
      (L.map Complex.ofRealHom-((k:ℂ)*Complex.I) • 1)*
        ((squaredSupport L (k^2))⁻¹).map Complex.ofRealHom := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_assoc,opposite_shift_product]
  have H := (actual_squared_support_posDef L PL _ (sq_nonneg k)).isUnit
  have J := congrArg (Complex.ofRealHom.mapMatrix)
    (Matrix.mul_nonsing_inv (squaredSupport L (k^2)) ((Matrix.isUnit_iff_isUnit_det _).1 H))
  change Complex.ofRealHom.mapMatrix (squaredSupport L (k^2)) *
    Complex.ofRealHom.mapMatrix (squaredSupport L (k^2))⁻¹=1
  simpa only [map_mul,map_one] using J

theorem actual_shifted_support_isUnit (L : Matrix ι ι ℝ) (PL : L.PosDef) (k : ℝ) :
    IsUnit (shiftedSupport L k) := by
  have Z : shiftedSupport L k *
      ((L.map Complex.ofRealHom-((k:ℂ)*Complex.I) • 1)*
        ((squaredSupport L (k^2))⁻¹).map Complex.ofRealHom)=1 := by
    rw [← Matrix.mul_assoc,opposite_shift_product]
    have H := (actual_squared_support_posDef L PL _ (sq_nonneg k)).isUnit
    have J := congrArg (Complex.ofRealHom.mapMatrix)
      (Matrix.mul_nonsing_inv (squaredSupport L (k^2)) ((Matrix.isUnit_iff_isUnit_det _).1 H))
    change Complex.ofRealHom.mapMatrix (squaredSupport L (k^2)) *
      Complex.ofRealHom.mapMatrix (squaredSupport L (k^2))⁻¹=1
    simpa only [map_mul,map_one] using J
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse Z)

theorem actual_inverse_weight_posDef (L : Matrix ι ι ℝ) (PL : L.PosDef)
    (lam : ℝ) (lam0 : 0≤lam) : (L⁻¹*(squaredSupport L lam)⁻¹).PosDef := by
  have H : (Lᴴ*L*L).PosDef := by
    have J := PL.conjTranspose_mul_mul_same PL.mulVec_injective
    exact J
  rw [PL.isHermitian.eq] at H
  rw [← Matrix.mul_inv_rev]
  apply Matrix.PosDef.inv
  change ((L^2+lam • 1)*L).PosDef
  rw [Matrix.add_mul,pow_two,smul_mul_assoc,Matrix.one_mul]
  exact H.add_posSemidef (PL.posSemidef.smul lam0)

theorem actual_shifted_reference_alpha_identity (L : Matrix ι ι ℝ) (PL : L.PosDef)
    (lam : ℝ) (lam0 : 0≤lam) :
    L*(squaredSupport L lam)⁻¹=L⁻¹-lam • (L⁻¹*(squaredSupport L lam)⁻¹) := by
  let B := (squaredSupport L lam)⁻¹
  have J : squaredSupport L lam * B=1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
      (actual_squared_support_posDef L PL lam lam0).isUnit)
  change (L^2+lam • 1)*B=1 at J
  rw [Matrix.add_mul,smul_mul_assoc,Matrix.one_mul,pow_two] at J
  have E : (L*L)*B=1-lam • B := eq_sub_of_add_eq J
  let _ : Invertible L := PL.isUnit.invertible
  change L*B=L⁻¹-lam • (L⁻¹*B)
  calc
    L*B=L⁻¹*((L*L)*B) := by
      rw [← Matrix.mul_assoc (L⁻¹) (L*L) B,← Matrix.mul_assoc (L⁻¹) L L,
        Matrix.inv_mul_of_invertible,Matrix.one_mul]
    _ = _ := by rw [E,Matrix.mul_sub,Matrix.mul_one,mul_smul_comm]

#print axioms actual_squared_support_posDef
#print axioms actual_shifted_support_inverse
#print axioms actual_shifted_support_isUnit
#print axioms actual_inverse_weight_posDef
#print axioms actual_shifted_reference_alpha_identity

end
end SAQG.Quantum.Section05
