import Dynamics.DressedMotionFirstJet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The literal Euclidean proper-time integral for the measured
first-order compliance. The integrals converge entry by entry. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum MeasureTheory
open scoped Matrix
set_option maxHeartbeats 650000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def mountFreeDecay (S : SpectralPort ι) (t : ℝ) : Matrix ι ι ℝ :=
  diagonal fun i => Real.exp (-t*S.mass i)

theorem actual_measured_compliance_integral (S : SpectralPort ι) (i j : ι) :
    let F := fun t => (mountFreeDecay S t*vecMulVec S.column S.column*mountFreeDecay S t) i j
    IntegrableOn F (Set.Ioi 0) ∧
      (∫ t in Set.Ioi 0,F t)=measuredMountCompliance S i j := by
  intro F
  let a := -(S.mass i+S.mass j)
  let w := S.column i*S.column j
  have ha : a<0 := neg_neg_of_pos (add_pos (S.positive i) (S.positive j))
  have he : F=fun t => w*Real.exp (a*t) := by
    funext t
    simp only [F,mountFreeDecay,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.vecMulVec_apply]
    have hh : Real.exp (-t*S.mass i)*Real.exp (-t*S.mass j)=Real.exp (a*t) := by
      rw [←Real.exp_add]
      congr 1
      unfold a
      ring
    rw [show Real.exp (-t*S.mass i)*(S.column i*S.column j)*Real.exp (-t*S.mass j)=
      w*(Real.exp (-t*S.mass i)*Real.exp (-t*S.mass j)) by unfold w; ring,hh]
  rw [he]
  constructor
  · exact (integrableOn_exp_mul_Ioi ha 0).const_mul w
  · rw [integral_const_mul,integral_exp_mul_Ioi ha]
    simp only [mul_zero,Real.exp_zero]
    rw [show a=-(S.mass i+S.mass j) from rfl,neg_div_neg_eq]
    simp [w,measuredMountCompliance,div_eq_mul_inv]

#print axioms actual_measured_compliance_integral
end SAQG.Full.Dynamics
