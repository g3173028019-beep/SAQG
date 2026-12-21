import Gravity.MaterialQuietCompactFrame

/-! Exact deck transformation of the moving registered compact field.
This geometric seam fact is separate from uniqueness of a local PDE solution
and from compactness of any common tube. -/
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator ComplexConjugate
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 850000

private theorem Ws_block_commute (X : M3) (hX : Block X) : Ws*X=X*Ws := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ws,Matrix.diagonal_mul,Matrix.mul_diagonal,neg_mul,mul_neg,lower] at *
  all_goals first
    | exact hX _ _ (by decide)
    | rw [hX _ _ (by decide)]; simp

private theorem Ws_off_anticommute (u v : ℂ) : Ws*(-off u v)=off u v*Ws := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ws,off,Matrix.diagonal_mul,Matrix.mul_diagonal,neg_mul,mul_neg]

private theorem Ws_exp_off (u v : ℂ) : Ws*exp (-off u v)=exp (off u v)*Ws := by
  have he : SemiconjBy Ws (-off u v) (off u v) := Ws_off_anticommute u v
  exact he.exp_right

private theorem Ws_exp_block (X : M3) (t : ℝ) (hX : Block X) : Ws*E X t=E X t*Ws := by
  have hs : SemiconjBy Ws (t • X) (t • X) := by
    change Ws*(t • X)=(t • X)*Ws
    rw [Matrix.mul_smul,Matrix.smul_mul,Ws_block_commute X hX]
  exact hs.exp_right

private theorem Ws_Euler_commute (α θ γ : ℝ) : Ws*G α θ γ=G α θ γ*Ws := by
  have h₁ : Commute Ws (E t3 α) := Ws_exp_block t3 α t3_generator_block
  have h₂ : Commute Ws (E t2 θ) := Ws_exp_block t2 θ t2_generator_block
  have h₃ : Commute Ws (E t3 γ) := Ws_exp_block t3 γ t3_generator_block
  exact (h₁.mul_right h₂).mul_right h₃

/-- Same physical compact point after one turn in the registered chart,
with the off-block sign change and the actual right return matrix. -/
theorem actual_registered_moving_right_return (κ k y Zc zbar θ χ : ℝ) (u v : ℂ) :
    movingRegisteredCompact κ k (y+2*Real.pi) (-off u v) Zc zbar θ χ =
      movingRegisteredCompact κ k y (off u v) Zc zbar θ χ*Ws := by
  let C := E (T0 κ) Zc
  let G₀ := G (k*zbar+χ) θ (k*zbar-χ)
  have hC : Commute Ws C := Ws_exp_block _ _ (T0_block κ)
  have hG : Commute Ws G₀ := Ws_Euler_commute _ _ _
  have hSem : SemiconjBy Ws (exp (-off u v)) (exp (off u v)) := Ws_exp_off u v
  have h := hSem.mul_right (hC.mul_right hG)
  unfold movingRegisteredCompact
  rw [actual_right_return]
  simpa only [SemiconjBy,Matrix.mul_assoc,C,G₀] using congrArg (fun M : M3 => P0 y*M) h.eq


#print axioms actual_registered_moving_right_return
end
end SAQG.Sections.Gravity.MaterialGramConnection

