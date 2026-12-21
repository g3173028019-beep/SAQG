import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! §11.1, original rotating marks and the resolved triangular/cotangent measure.
A material sample and a derivative matrix are the stated discretization, not a
discrete product rule.  No unregulated infinite determinant is used. -/

open Matrix MeasureTheory
open scoped Matrix
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
noncomputable section

def rotatingP (ε δ n y : ℝ) : Fin 2 → ℝ :=
  ![ε * Real.cos (n*y) / n, δ * Real.sin (n*y) / n]

def rotatingQ (ε δ n y : ℝ) : Fin 2 → ℝ :=
  ![ε * Real.sin (n*y), -δ * Real.cos (n*y)]

def rotatingRows (ε δ n y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i => ![rotatingP ε δ n y, rotatingQ ε δ n y] i

theorem actual_rotating_q_negative_derivative (ε δ n y : ℝ) (hn : n ≠ 0) (k : Fin 2) :
    HasDerivAt (fun z => rotatingP ε δ n z k) (-rotatingQ ε δ n y k) y := by
  have H : HasDerivAt (fun z : ℝ => n*z) n y := by
    simpa using (hasDerivAt_id y).const_mul n
  fin_cases k
  · exact ((H.cos.const_mul ε).div_const n).congr_deriv (by
      change ε * (-Real.sin (n*y)*n) / n = -rotatingQ ε δ n y 0
      simp only [rotatingQ, Matrix.cons_val_zero]
      field_simp)
  · exact ((H.sin.const_mul δ).div_const n).congr_deriv (by
      change δ * (Real.cos (n*y)*n) / n = -rotatingQ ε δ n y 1
      simp only [rotatingQ, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp)

theorem actual_rotating_row_determinant (ε δ n y : ℝ) :
    (rotatingRows ε δ n y).det = -ε*δ/n := by
  rw [Matrix.det_fin_two]
  simp only [rotatingRows, rotatingP, rotatingQ,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have H := Real.sin_sq_add_cos_sq (n*y)
  by_cases hn : n=0
  · subst n
    simp
  field_simp
  linear_combination -ε*δ*H

theorem actual_rotating_circle_registration
    (ε δ n y : ℝ) (hn : n ≠ 0) (ξ : Fin 2 → ℝ → ℝ)
    (D : ∀ k, DifferentiableAt ℝ (ξ k) y) :
    (∑ k, rotatingQ ε δ n y k * ξ k y) +
      deriv (fun z => ∑ k, rotatingP ε δ n z k * ξ k z) y =
      ∑ k, rotatingP ε δ n y k * deriv (ξ k) y := by
  have X (k : Fin 2) := (actual_rotating_q_negative_derivative ε δ n y hn k).mul
    (D k).hasDerivAt
  rw [Fin.sum_univ_two,Fin.sum_univ_two,
    show (fun z => ∑ k, rotatingP ε δ n z k * ξ k z) =
      (fun z => rotatingP ε δ n z 0 * ξ 0 z + rotatingP ε δ n z 1 * ξ 1 z) by
        funext z; rw [Fin.sum_univ_two]]
  have h := (X 0 |>.add (X 1)).deriv
  change deriv (fun z => rotatingP ε δ n z 0 * ξ 0 z + rotatingP ε δ n z 1 * ξ 1 z) y = _ at h
  rw [h]
  ring

variable {ι : Type*}

def sampleBlockIndex : (ι ⊕ ι) ≃ (Fin 2 × ι) where
  toFun := Sum.elim (fun j => (0,j)) (fun j => (1,j))
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv i := by cases i <;> simp
  right_inv := by rintro ⟨a,b⟩; fin_cases a <;> simp

@[simp] private theorem sampleBlockIndex_inl (j : ι) :
    sampleBlockIndex (Sum.inl j) = (0,j) := rfl

@[simp] private theorem sampleBlockIndex_inr (j : ι) :
    sampleBlockIndex (Sum.inr j) = (1,j) := rfl

variable [Fintype ι] [DecidableEq ι]

def sampledLocalRows (ε δ n : ℝ) (y : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.reindex sampleBlockIndex.symm sampleBlockIndex.symm
    (Matrix.blockDiagonal (fun j => rotatingRows ε δ n (y j)))

def sampledDerivativeShear (D : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 1 0 D 1

def actualResolvedJacobian (ε δ n : ℝ) (y : ι → ℝ) (D : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := sampledDerivativeShear D * sampledLocalRows ε δ n y

theorem original_resolved_local_row_readout (ε δ n : ℝ) (y : ι → ℝ)
    (ξ : ι ⊕ ι → ℝ) (j : ι) :
    (sampledLocalRows ε δ n y *ᵥ ξ) (.inl j) =
      rotatingP ε δ n (y j) 0 * ξ (.inl j) + rotatingP ε δ n (y j) 1 * ξ (.inr j) ∧
    (sampledLocalRows ε δ n y *ᵥ ξ) (.inr j) =
      rotatingQ ε δ n (y j) 0 * ξ (.inl j) + rotatingQ ε δ n (y j) 1 * ξ (.inr j) := by
  have hsingle (f : ι → ℝ) : (∑ k, if j=k then f k else 0)=f j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ B
      simp [Ne.symm B]
    · simp
  constructor <;>
    (simp only [sampledLocalRows, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
       Matrix.blockDiagonal_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
       sampleBlockIndex_inl, sampleBlockIndex_inr, rotatingRows,
       Matrix.cons_val_zero, Matrix.cons_val_one, ite_mul, zero_mul]
     exact congrArg₂ (· + ·) (hsingle _) (hsingle _))

theorem original_resolved_m_reads_q_plus_du
    (ε δ n : ℝ) (y : ι → ℝ) (D : Matrix ι ι ℝ) (ξ : ι ⊕ ι → ℝ) (j : ι) :
    (actualResolvedJacobian ε δ n y D *ᵥ ξ) (.inl j) =
      (sampledLocalRows ε δ n y *ᵥ ξ) (.inl j) ∧
    (actualResolvedJacobian ε δ n y D *ᵥ ξ) (.inr j) =
      (sampledLocalRows ε δ n y *ᵥ ξ) (.inr j) +
      (D *ᵥ fun k => (sampledLocalRows ε δ n y *ᵥ ξ) (.inl k)) j := by
  rw [actualResolvedJacobian, ← Matrix.mulVec_mulVec]
  constructor <;> simp [sampledDerivativeShear, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.one_apply, ite_mul, add_comm]

theorem original_resolved_triangular_det (ε δ n : ℝ) (y : ι → ℝ) (D : Matrix ι ι ℝ) :
    (actualResolvedJacobian ε δ n y D).det = ∏ j, (rotatingRows ε δ n (y j)).det := by
  rw [actualResolvedJacobian, Matrix.det_mul, sampledDerivativeShear,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, one_mul, sampledLocalRows,
    Matrix.det_reindex_self, Matrix.det_blockDiagonal]

theorem original_resolved_triangular_abs_jacobian
    (ε δ n : ℝ) (y : ι → ℝ) (D : Matrix ι ι ℝ) :
    |(actualResolvedJacobian ε δ n y D).det| = ∏ j, |(rotatingRows ε δ n (y j)).det| := by
  rw [original_resolved_triangular_det]
  exact Finset.abs_prod _ _

theorem original_resolved_triangular_regular (ε δ n : ℝ)
    (he : ε ≠ 0) (hd : δ ≠ 0) (hn : n ≠ 0) (y : ι → ℝ) (D : Matrix ι ι ℝ) :
    (actualResolvedJacobian ε δ n y D).det ≠ 0 := by
  rw [original_resolved_triangular_det]
  exact Finset.prod_ne_zero_iff.2 fun y _ => by
    rw [actual_rotating_row_determinant]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr he) hd) hn

def conditionalResolvedCotangent (J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := J⁻¹ᵀ

theorem original_resolved_exact_cotangent_pairing (J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (hJ : J.det ≠ 0) (ξ π : ι ⊕ ι → ℝ) :
    (conditionalResolvedCotangent J *ᵥ π) ⬝ᵥ (J *ᵥ ξ) = π ⬝ᵥ ξ := by
  have H : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  rw [conditionalResolvedCotangent, dotProduct_mulVec, ← mulVec_transpose,
    Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ H,
    Matrix.transpose_one, Matrix.one_mulVec]

theorem original_resolved_reciprocal_jacobian (J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (hJ : J.det ≠ 0) :
    |(conditionalResolvedCotangent J).det| * |J.det| = 1 := by
  rw [conditionalResolvedCotangent, Matrix.det_transpose, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, abs_inv]
  exact inv_mul_cancel₀ (abs_ne_zero.mpr hJ)

theorem original_resolved_actual_volume_readback
    (J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (hJ : J.det ≠ 0) :
    Measure.map J.mulVecLin volume = ENNReal.ofReal (|J.det|⁻¹) • volume := by
  simpa only [abs_inv] using Real.map_matrix_volume_pi_eq_smul_volume_pi hJ

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.actual_rotating_q_negative_derivative
#print axioms SAQG.Sections.Gravity.Section11.actual_rotating_row_determinant
#print axioms SAQG.Sections.Gravity.Section11.actual_rotating_circle_registration
#print axioms SAQG.Sections.Gravity.Section11.original_resolved_local_row_readout
#print axioms SAQG.Sections.Gravity.Section11.original_resolved_m_reads_q_plus_du
#print axioms SAQG.Sections.Gravity.Section11.original_resolved_triangular_det
#print axioms SAQG.Sections.Gravity.Section11.original_resolved_triangular_abs_jacobian
#print axioms SAQG.Sections.Gravity.Section11.original_resolved_triangular_regular
#print axioms SAQG.Sections.Gravity.Section11.original_resolved_exact_cotangent_pairing
#print axioms SAQG.Sections.Gravity.Section11.original_resolved_reciprocal_jacobian
#print axioms SAQG.Sections.Gravity.Section11.original_resolved_actual_volume_readback
