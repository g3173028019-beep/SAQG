import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! §17: exact positive actuator in the actual diagonal frame of B, with
p the modeled rank-one port transported through that same frame. -/
namespace SAQG.Full.Dynamics
open Set Matrix MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 850000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shearActuator (m p : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => p i*p j/(m i+m j)

theorem shear_actuator_sylvester (m p : ι → ℝ) (hm : ∀ i, 0<m i) :
    shearActuator m p * Matrix.diagonal m + Matrix.diagonal m * shearActuator m p =
      Matrix.vecMulVec p p := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, shearActuator,
    Matrix.vecMulVec_apply]
  field_simp [(add_pos (hm i) (hm j)).ne']
  <;> ring

theorem shear_actuator_unique (m p : ι → ℝ) (hm : ∀ i, 0<m i)
    (A : Matrix ι ι ℝ)
    (hA : A * Matrix.diagonal m + Matrix.diagonal m * A = Matrix.vecMulVec p p) :
    A = shearActuator m p := by
  ext i j
  have h := congrArg (fun K : Matrix ι ι ℝ => K i j) hA
  simp only [Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.vecMulVec_apply] at h
  unfold shearActuator
  apply (eq_div_iff (add_pos (hm i) (hm j)).ne').mpr
  linarith [show A i j * (m i+m j) = A i j*m j+m i*A i j by ring]

theorem shear_actuator_exact_heat_integral (m p : ι → ℝ) (hm : ∀ i, 0<m i) (i j : ι) :
    shearActuator m p i j =
      ∫ t in Ioi (0:ℝ), p i*p j*Real.exp (-(m i+m j)*t) := by
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos (add_pos (hm i) (hm j)))]
  simp only [shearActuator,mul_zero,Real.exp_zero,div_eq_mul_inv,inv_neg,neg_one_mul,neg_neg]

theorem shear_actuator_posSemidef (m p : ι → ℝ) (hm : ∀ i, 0<m i) :
    (shearActuator m p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [Matrix.conjTranspose, shearActuator, mul_comm, add_comm]
  · intro u
    let g := fun i j (t : ℝ) =>
      (u i*p i)*(u j*p j)*Real.exp (-(m i+m j)*t)
    have hi (i j : ι) : IntegrableOn (g i j) (Ioi (0:ℝ)) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos (add_pos (hm i) (hm j))) _).const_mul _
    have hS :
        (star u ⬝ᵥ (shearActuator m p *ᵥ u)) =
          ∫ t in Ioi (0:ℝ), (∑ i, u i*p i*Real.exp (-m i*t))^2 := by
      unfold dotProduct mulVec
      simp only [Pi.star_apply, star_trivial, Finset.mul_sum]
      have hsum (t : ℝ) : (∑ i, u i*p i*Real.exp (-m i*t))^2 = ∑ i, ∑ j, g i j t := by
        rw [pow_two, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        unfold g
        rw [show -(m i+m j)*t = -m i*t+ -m j*t by ring,Real.exp_add]
        ring
      simp_rw [hsum]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hi i j)]
      simp only [dotProduct,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [shear_actuator_exact_heat_integral m p hm i j]
      unfold g
      simp only [integral_const_mul]
      ring
    rw [hS]
    exact integral_nonneg fun _ => sq_nonneg _

#print axioms shear_actuator_sylvester
#print axioms shear_actuator_unique
#print axioms shear_actuator_exact_heat_integral
#print axioms shear_actuator_posSemidef
end
end SAQG.Full.Dynamics
