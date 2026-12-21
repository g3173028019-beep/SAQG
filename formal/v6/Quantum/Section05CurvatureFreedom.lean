import Quantum.CurvatureProperTime

/-! Original §5.7: the nonminimal scalar curvature term is a genuine
operator change away from flat space. Its scalar endomorphism trace
feeds the existing geometric heat coefficient without changing the
flat operator, masses or spectrum. -/
noncomputable section
open Matrix
open scoped Matrix
namespace SAQG.Quantum.Section05
open SAQG.Quantum.CurvatureProperTime
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def nonminimalScalarOperator (A : Matrix ι ι ℝ) (ξ R : ℝ) : Matrix ι ι ℝ :=
  A+(ξ*R) • (1:Matrix ι ι ℝ)

omit [Fintype ι] in
theorem actual_nonminimal_flat_operator (A : Matrix ι ι ℝ) (ξ : ℝ) :
    nonminimalScalarOperator A ξ 0=A := by simp [nonminimalScalarOperator]

theorem actual_nonminimal_flat_spectral_polynomial (A : Matrix ι ι ℝ) (ξ z : ℝ) :
    (nonminimalScalarOperator A ξ 0+z • (1:Matrix ι ι ℝ)).det =
      (A+z • (1:Matrix ι ι ℝ)).det := by rw [actual_nonminimal_flat_operator]

theorem actual_nonminimal_endomorphism_trace (ξ : ℝ) :
    ((ξ • (1:Matrix ι ι ℝ)).trace : ℝ)=ξ*(Fintype.card ι:ℝ) := by
  rw [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]

theorem actual_four_scalar_nonminimal_a1_shift (ξ : ℝ) :
    laplaceA1 4 ((ξ • (1:Matrix (Fin 4) (Fin 4) ℝ)).trace)-laplaceA1 4 0=-4*ξ := by
  rw [actual_nonminimal_endomorphism_trace]
  unfold laplaceA1
  simp only [Fintype.card_fin,Nat.cast_ofNat]
  ring

#print axioms actual_nonminimal_flat_operator
#print axioms actual_nonminimal_flat_spectral_polynomial
#print axioms actual_four_scalar_nonminimal_a1_shift
end SAQG.Quantum.Section05
