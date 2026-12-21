import Gravity.MaterialCKActualProjectedTimeSolve

/-! Exact native order-of-limits coordinates. The unscaled coefficients
are read from the same computed C; no assumption about their eventual
value. Divide the shared ε only at nonzero launch amplitude. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference Matrix
open scoped Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 900000

def actualSourceGradientMatrix (α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (![α,β,1] : Fin 3→ℝ)

theorem time_gradient_inverse_exact (α β : ℝ) (ha : α≠0) (hb : β≠0) :
    (actualSourceGradientMatrix α⁻¹ β⁻¹) * actualSourceGradientMatrix α β = 1 := by
  rw [actualSourceGradientMatrix,actualSourceGradientMatrix,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  show (fun i : Fin 3 => (![α⁻¹,β⁻¹,1] : Fin 3→ℝ) i * (![α,β,1] : Fin 3→ℝ) i) =
    (fun _ : Fin 3 => 1)
  funext i
  fin_cases i <;> simp [ha,hb]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- An exact normalized RHS factor (e.g. from the actual analytic
undriven-plus-driven acceleration calculation) can now be used in
the inverse of the scaled actual mixed table. -/
theorem original_actual_C_ordered_rescaling_at_finite_nonzero_amplitude
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hf : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (N : Fin 9→Tangent)
    (hr : (actualMaterialNineNormalMatrix κ F U Ui q d N).det ≠ 0)
    (hs : ∀ a i j : Fin 3, targetPair κ (N (Fin.natAdd 6 a))
      (secondForm F U Ui (d i.succ) (d j.succ) q)=0)
    (ε α β : ℝ) (he : ε≠0) (ha : α≠0) (hb : β≠0)
    (T : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3→ℝ) (hT : T.det ≠ 0)
    (hRows : actualSourceProjectedMixedRows κ F U Ui q d N =
      ε • (T * actualSourceGradientMatrix α β))
    (hRhs : actualSourceProjectedTimeRhs κ F U Ui q d N = ε • b) :
    actualSourceMixedTimeCoefficients (actualMaterialMissingArray κ F U Ui q d N) =
      actualSourceGradientMatrix α⁻¹ β⁻¹ *ᵥ (T⁻¹ *ᵥ b) := by
  let X := actualSourceMixedTimeCoefficients (actualMaterialMissingArray κ F U Ui q d N)
  let K := actualSourceGradientMatrix α β
  have eq := original_computed_C_exact_physical_projected_time_rows κ hf d N hr hs
  rw [hRows,hRhs,Matrix.smul_mulVec,←Matrix.mulVec_mulVec] at eq
  have E : T *ᵥ (K *ᵥ X) = b := by
    funext i
    have h := congrArg (fun v : Fin 3→ℝ=>v i) eq
    exact mul_left_cancel₀ he h
  have qE := congrArg (fun u => T⁻¹ *ᵥ u) E
  change T⁻¹ *ᵥ (T *ᵥ (K *ᵥ X)) = T⁻¹ *ᵥ b at qE
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT),Matrix.one_mulVec] at qE
  rw [←qE,Matrix.mulVec_mulVec,time_gradient_inverse_exact α β ha hb,Matrix.one_mulVec]

#print axioms time_gradient_inverse_exact
#print axioms original_actual_C_ordered_rescaling_at_finite_nonzero_amplitude
end
end SAQG.Sections.Gravity.MaterialGramConnection
