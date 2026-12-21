import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The actual two-sided exponential in §17, and the scalar derivative
of its whole squared mass, in the same finite matrix algebra. -/
namespace SAQG.Full.Dynamics
open NormedSpace
noncomputable section
set_option maxHeartbeats 1000000

section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [StarRing A] [ContinuousStar A] [StarModule ℝ A]

def signedVertexMass (X B : A) (t : ℝ) : A :=
  exp (t • X)*B*exp (t • X)

theorem signed_vertex_amplitude_derivative (X B : A) :
    HasDerivAt (signedVertexMass X B) (X*B+B*X) 0 := by
  have hU : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const X (0:ℝ)
  have hpoint : signedVertexMass X B =
      (fun t : ℝ => exp (t • X)*B)*(fun t : ℝ => exp (t • X)) := by
    funext t
    rfl
  rw [hpoint]
  simpa only [zero_smul,exp_zero,one_mul,mul_one] using (hU.mul_const B).mul hU

theorem signed_vertex_squared_mass_derivative (X B : A)
    (hX : star X = -X) (hB : star B = B) :
    HasDerivAt (fun t : ℝ => star (signedVertexMass X B t)*signedVertexMass X B t)
      (B*(X*B+B*X)-(X*B+B*X)*B) 0 := by
  have h := signed_vertex_amplitude_derivative X B
  have hstar : star (X*B+B*X) = -(X*B+B*X) := by
    simp only [star_add,star_mul,hX,hB,mul_neg,neg_mul]
    abel
  have h0 : signedVertexMass X B 0=B := by simp [signedVertexMass]
  have D := h.star.mul h
  rw [h0,hB,hstar] at D
  rw [neg_mul] at D
  convert D using 1 <;> abel

theorem signed_vertex_unity (X : A) (hX : star X = -X) (t : ℝ) :
    exp (t • X) ∈ unitary A := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, star_trivial, hX, smul_neg]

theorem signed_vertex_squared_mass_unitary_conjugation (X B : A)
    (hX : star X = -X) (hB : star B = B) (t : ℝ) :
    let U := exp (t • X)
    star (signedVertexMass X B t)*signedVertexMass X B t = star U*(B*B)*U := by
  intro U
  have hUU : star U*U=1 := (Unitary.mem_iff.mp (signed_vertex_unity X hX t)).1
  calc
    _ = star U*B*(star U*U)*B*U := by unfold signedVertexMass; simp only [U,star_mul,hB]; noncomm_ring
    _ = _ := by rw [hUU,mul_one]; noncomm_ring
end Algebra

section Matrix
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual complex scalar insertion is i[B,P]; the spin insertion
is iP, not an independent fitted frequency-squared vertex. -/
theorem two_gap_matrix_vertex_derivatives (A B P : Matrix ι ι ℂ)
    (hA : star A=A) (hB : star B=B) (hP : A*B+B*A=P) :
    let X := Complex.I • A
    HasDerivAt (signedVertexMass X B) (Complex.I • P) 0 ∧
      HasDerivAt (fun t : ℝ => star (signedVertexMass X B t)*signedVertexMass X B t)
        (Complex.I • (B*P-P*B)) 0 := by
  intro X
  have hX : star X = -X := by
    simp only [X,star_smul,hA,Complex.star_def,Complex.conj_I,neg_smul]
  have hPair : X*B+B*X=Complex.I • P := by
    simp only [X,smul_mul_assoc,mul_smul_comm,← smul_add,hP]
  refine ⟨?_,?_⟩
  · rw [← hPair]
    exact signed_vertex_amplitude_derivative X B
  · have h := signed_vertex_squared_mass_derivative X B hX hB
    rw [hPair,mul_smul_comm,smul_mul_assoc,← smul_sub] at h
    exact h

#print axioms signed_vertex_squared_mass_unitary_conjugation
#print axioms two_gap_matrix_vertex_derivatives
end Matrix
end
end SAQG.Full.Dynamics
