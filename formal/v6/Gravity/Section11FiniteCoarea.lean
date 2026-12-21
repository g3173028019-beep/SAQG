import Gravity.Section11ResolvedRows
import Mathlib.Analysis.Matrix.Order

/-! §11.1 finite flat-configuration alternative. A normal chart for the actual
full-row-rank mark map is constructed from the positive Gram square root.
An isometry into the horizontal displacement space, not an unnormalized
parametrization of a fibre, fixes the volume of the quotient. -/
open Matrix MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

def markGram (D : Matrix ι κ ℝ) := D * Dᵀ

def finiteCoareaDensity (D : Matrix ι κ ℝ) : ℝ := (Real.sqrt (markGram D).det)⁻¹

def markRoot (D : Matrix ι κ ℝ) : Matrix ι ι ℝ := CFC.sqrt (markGram D)

def horizontalMarkChart (D : Matrix ι κ ℝ) : Matrix κ ι ℝ := Dᵀ * (markRoot D)⁻¹

omit [DecidableEq ι] in
theorem original_mark_gram_positive (D : Matrix ι κ ℝ) (H : Function.Injective Dᵀ.mulVec) :
    (markGram D).PosDef := by
  simpa only [markGram, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using Matrix.PosDef.conjTranspose_mul_self Dᵀ H

private theorem gramRootFacts (D : Matrix ι κ ℝ) (H : Function.Injective Dᵀ.mulVec) :
    (markRoot D)ᵀ = markRoot D ∧ markRoot D * markRoot D = markGram D ∧
      (markRoot D).det = Real.sqrt (markGram D).det ∧ IsUnit (markRoot D).det := by
  have P := original_mark_gram_positive D H
  have S : (markRoot D).PosSemidef := (CFC.sqrt_nonneg (markGram D)).posSemidef
  have sym : (markRoot D)ᵀ = markRoot D := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using S.isHermitian.eq
  have p2 : markRoot D * markRoot D = markGram D := by
    simpa only [markRoot, pow_two] using CFC.sq_sqrt (markGram D)
  have dd : (markRoot D).det = Real.sqrt (markGram D).det := by
    have W := P.posSemidef.det_sqrt
    rw [RCLike.sqrt_of_nonneg P.det_pos.le] at W
    exact W
  exact ⟨sym,p2,dd,isUnit_iff_ne_zero.mpr (dd ▸ (Real.sqrt_pos.2 P.det_pos).ne')⟩

/-- HᵀH=1 is the exact Euclidean metric of this horizontal coordinate.
The physical mark carried by that chart is multiplication by its actual
positive root. The identities give the canonical horizontal representative. -/
theorem original_horizontal_mark_chart
    (D : Matrix ι κ ℝ) (H : Function.Injective Dᵀ.mulVec) :
    (horizontalMarkChart D)ᵀ * horizontalMarkChart D = 1 ∧
      D * horizontalMarkChart D = markRoot D ∧
      ∀ w, D *ᵥ w = 0 → (horizontalMarkChart D)ᵀ *ᵥ w = 0 := by
  obtain ⟨S,Q,_,U⟩ := gramRootFacts D H
  have K : ((markRoot D)⁻¹)ᵀ = (markRoot D)⁻¹ := by rw [Matrix.transpose_nonsing_inv, S]
  have L : D * horizontalMarkChart D = markRoot D := by
    rw [horizontalMarkChart, ← Matrix.mul_assoc, ← markGram, ← Q,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ U, Matrix.mul_one]
  refine ⟨?_,L,?_⟩
  · rw [show (horizontalMarkChart D)ᵀ = (markRoot D)⁻¹ * D by
      rw [horizontalMarkChart, Matrix.transpose_mul, K, Matrix.transpose_transpose],
      Matrix.mul_assoc, L, Matrix.nonsing_inv_mul _ U]
  · intro w hw
    rw [horizontalMarkChart, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]

theorem original_finite_flat_slide_coarea
    (D : Matrix ι κ ℝ) (H : Function.Injective Dᵀ.mulVec) :
    Measure.map (D*horizontalMarkChart D).mulVecLin volume =
      ENNReal.ofReal (finiteCoareaDensity D) • volume := by
  obtain ⟨_,_,S,U⟩ := gramRootFacts D H
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (M:=markRoot D) (isUnit_iff_ne_zero.mp U)
  rw [(original_horizontal_mark_chart D H).2.1]
  rw [h, abs_inv, S, abs_of_nonneg (Real.sqrt_nonneg _), finiteCoareaDensity]

theorem original_finite_flat_slide_simultaneous_scaling (D : Matrix ι κ ℝ) (s : ℝ)
    (hs : 0<s) :
    finiteCoareaDensity (s • D) = (s ^ Fintype.card ι)⁻¹ * finiteCoareaDensity D := by
  have h : markGram (s • D) = (s*s) • markGram D := by
    simp only [markGram, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [finiteCoareaDensity, h, Matrix.det_smul]
  rw [Real.sqrt_mul (by positivity), mul_pow, Real.sqrt_mul_self (by positivity), _root_.mul_inv_rev, mul_comm]

/-- The registered mark itself is the lower block after the actual
finite triangular rule. It has independent readings, not an assumed
surjective substitute matrix. -/
def originalSampleMark (ε δ n : ℝ) (y : ι → ℝ) (Dy : Matrix ι ι ℝ) :
    Matrix ι (ι ⊕ ι) ℝ := (actualResolvedJacobian ε δ n y Dy).submatrix Sum.inr id

theorem original_actual_sample_mark_independent
    (ε δ n : ℝ) (he : ε ≠ 0) (hd : δ ≠ 0) (hn : n ≠ 0) (y : ι → ℝ)
    (Dy : Matrix ι ι ℝ) :
    Function.Injective (originalSampleMark ε δ n y Dy)ᵀ.mulVec := by
  let J := actualResolvedJacobian ε δ n y Dy
  let embed (v : ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim 0 v
  have H (v : ι → ℝ) : (originalSampleMark ε δ n y Dy)ᵀ *ᵥ v = Jᵀ *ᵥ embed v := by
    funext i
    simp [originalSampleMark, J, embed, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  intro a b h
  rw [H a,H b] at h
  have In : Function.Injective Jᵀ.mulVec :=
    Matrix.mulVec_injective_of_det_ne_zero (by
      rw [Matrix.det_transpose]
      exact original_resolved_triangular_regular ε δ n he hd hn y Dy)
  have W := In h
  exact funext fun j => congrFun W (.inr j)


theorem original_same_sample_uniform_tilt_scale
    (ε δ n : ℝ) (y : ι → ℝ) (Dy : Matrix ι ι ℝ) (s : ℝ) :
    originalSampleMark (s*ε) (s*δ) n y Dy = s • originalSampleMark ε δ n y Dy := by
  have H (a : ℝ) : rotatingRows (s*ε) (s*δ) n a = s • rotatingRows ε δ n a := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotatingRows,rotatingP,rotatingQ, mul_div_assoc, mul_assoc]
  have J : sampledLocalRows (s*ε) (s*δ) n y = s • sampledLocalRows ε δ n y := by
    ext i j
    simp only [sampledLocalRows, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
      Matrix.smul_apply, H, smul_eq_mul]
    split_ifs <;> simp
  unfold originalSampleMark actualResolvedJacobian
  rw [J, Matrix.mul_smul]
  rfl

theorem original_measured_finite_circle_coarea_scale
    (ε δ n : ℝ) (y : ι → ℝ) (Dy : Matrix ι ι ℝ) (s : ℝ) (hs : 0<s) :
    finiteCoareaDensity (originalSampleMark (s*ε) (s*δ) n y Dy) =
      (s ^ Fintype.card ι)⁻¹ * finiteCoareaDensity (originalSampleMark ε δ n y Dy) := by
  rw [original_same_sample_uniform_tilt_scale, original_finite_flat_slide_simultaneous_scaling _ _ hs]

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.original_mark_gram_positive
#print axioms SAQG.Sections.Gravity.Section11.original_horizontal_mark_chart
#print axioms SAQG.Sections.Gravity.Section11.original_finite_flat_slide_coarea
#print axioms SAQG.Sections.Gravity.Section11.original_finite_flat_slide_simultaneous_scaling
#print axioms SAQG.Sections.Gravity.Section11.original_actual_sample_mark_independent

#print axioms SAQG.Sections.Gravity.Section11.original_same_sample_uniform_tilt_scale
#print axioms SAQG.Sections.Gravity.Section11.original_measured_finite_circle_coarea_scale
