import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators Matrix
open Matrix NormedSpace
namespace SAQG.Quantum

abbrev Triplet := Fin 3

noncomputable def traceFree (A : Matrix Triplet Triplet ℝ) : Matrix Triplet Triplet ℝ :=
  A - (A.trace/3) • 1

noncomputable def comparisonDisplacement (L : ℝ) (A : Matrix Triplet Triplet ℝ) :
    Matrix Triplet Triplet ℝ := (L/4) • traceFree A

theorem traceFree_has_zero_trace (A : Matrix Triplet Triplet ℝ) : (traceFree A).trace = 0 := by
  simp [traceFree, Matrix.trace_sub, Matrix.trace_smul]

theorem trace_channel_dark (t : ℝ) : traceFree (t • (1 : Matrix Triplet Triplet ℝ)) = 0 := by
  have h : (t • (1 : Matrix Triplet Triplet ℝ)).trace/3 = t := by
    simp [Matrix.trace_smul]
  rw [traceFree, h, sub_self]

/-- This is one physical internal triplet, not an average across spokes.
The common gap controls the strength in the same prepared state. -/
noncomputable def tripletU (a b m L : ℝ) (H : Matrix Triplet Triplet ℝ) : Matrix Triplet Triplet ℂ :=
  exp ((Complex.I*((Real.sqrt (a*b)/m : ℝ) : ℂ)) • (comparisonDisplacement L H).map Complex.ofReal)

theorem exp_I_hermitian_det (A : Matrix Triplet Triplet ℂ) (hA : A.IsHermitian) (t : ℝ)
    (ht : A.trace = 0) :
    (exp ((Complex.I*(t:ℂ)) • A)).det = 1 := by
  let u := hA.eigenvectorUnitary
  let U : Matrix Triplet Triplet ℂ := u
  let e := fun i => (hA.eigenvalues i : ℂ)
  have hu : IsUnit U := Unitary.isUnit_coe (U := u)
  have hU : U⁻¹ = star U := by
    apply Matrix.inv_eq_right_inv
    exact Unitary.coe_mul_star_self u
  have he : A = U * diagonal e * U⁻¹ := by
    rw [hU]
    exact hA.spectral_theorem
  have hd : U.det * U⁻¹.det = 1 := by
    rw [← det_mul, hU]
    change (U*star U).det = _
    simp [U, Unitary.coe_mul_star_self u]
  have hde : (diagonal e).trace = 0 := by
    rw [Matrix.trace_diagonal]
    change (∑ i, (hA.eigenvalues i : ℂ)) = 0
    rwa [hA.trace_eq_sum_eigenvalues] at ht
  have he' : (Complex.I*(t:ℂ)) • A = U * (((Complex.I*(t:ℂ)) • diagonal e)) * U⁻¹ := by
    nth_rewrite 1 [he]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [he', Matrix.exp_conj U _ hu, det_mul, det_mul]
  calc
    U.det * (exp ((Complex.I*(t:ℂ)) • diagonal e)).det * U⁻¹.det =
        (exp ((Complex.I*(t:ℂ)) • diagonal e)).det := by
      rw [mul_right_comm, hd, one_mul]
    _ = 1 := by
      rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.det_diagonal]
      simp only [Pi.coe_exp, Pi.smul_apply, smul_eq_mul]
      rw [← NormedSpace.exp_sum]
      rw [← Finset.mul_sum]
      change exp ((Complex.I*(t:ℂ))*(diagonal e).trace) = 1
      simp [hde]

theorem tripletU_is_special_unitary (a b m L : ℝ) (H : Matrix Triplet Triplet ℝ)
    (hH : H.IsHermitian) : tripletU a b m L H ∈ Matrix.specialUnitaryGroup Triplet ℂ := by
  let A := (comparisonDisplacement L H).map Complex.ofReal
  have hr : (comparisonDisplacement L H).IsHermitian :=
    (hH.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))).smul (IsSelfAdjoint.all _)
  have hA : A.IsHermitian := by
    change Aᴴ = A
    ext i j
    simp only [A, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (hr.apply i j)
  have ht : A.trace = 0 := by
    have hx : (comparisonDisplacement L H).trace = 0 := by
      simp [comparisonDisplacement, Matrix.trace_smul, traceFree_has_zero_trace]
    change (∑ i, ((comparisonDisplacement L H i i : ℝ) : ℂ)) = 0
    rw [← Complex.ofReal_sum]
    exact_mod_cast hx
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · let B : Matrix Triplet Triplet ℂ := (Complex.I*((Real.sqrt (a*b)/m : ℝ) : ℂ)) • A
    have hsk := hA.isSelfAdjoint.smul_mem_skewAdjoint
      (r := Complex.I*((Real.sqrt (a*b)/m : ℝ) : ℂ)) (by
        simp [skewAdjoint.mem_iff, Complex.star_def, Complex.conj_I, neg_mul])
    have hs : Bᴴ = -B := (skewAdjoint.mem_iff.mp hsk)
    rw [Matrix.mem_unitaryGroup_iff]
    change exp B * (exp B)ᴴ = 1
    rw [← Matrix.exp_conjTranspose, hs, Matrix.exp_neg]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))
  · exact exp_I_hermitian_det A hA (Real.sqrt (a*b)/m) ht

noncomputable def shear (h : ℝ) : Matrix Triplet Triplet ℝ :=
  !![0,h,0; h,0,0; 0,0,0]

noncomputable def diagD : Matrix Triplet Triplet ℝ := diagonal ![1,1,0]
noncomputable def diagZ : Matrix Triplet Triplet ℝ := diagonal ![0,0,2]

noncomputable def tripletPair (A B : Matrix Triplet Triplet ℝ) : ℝ :=
  ∑ i, ∑ j, A i j*B i j

theorem shear_frobenius (L ab : ℝ) :
    ab*tripletPair (comparisonDisplacement L (shear 1))
      (comparisonDisplacement L (shear 1)) = ab*L^2/8 := by
  simp [tripletPair, comparisonDisplacement, traceFree, Matrix.trace,
    shear, Fin.sum_univ_succ, Matrix.of_apply, Matrix.one_apply]
  ring

theorem triplet_normalization_ratios :
    tripletPair (traceFree diagD) (traceFree diagD) = 2/3 ∧
    tripletPair (traceFree diagD) (traceFree diagZ) = -2*(2/3) ∧
    tripletPair (traceFree diagZ) (traceFree diagZ) = 4*(2/3) ∧
    tripletPair (traceFree (shear 1)) (traceFree (shear 1)) = 3*(2/3) := by
  norm_num [tripletPair, traceFree, Matrix.trace, diagD, diagZ,
    Matrix.diagonal_apply, shear, Fin.sum_univ_succ, Matrix.one_apply]

theorem unequal_sharing_weight (lambda L : ℝ) :
    (lambda*L/2)^2 = 4*lambda^2*(L/4)^2 := by ring

/-- A finite homogeneous anisotropy is an exact discriminator, even at
zero compact coupling when sinc is interpreted by its continuous limit. -/
theorem compact_orientation_strictly_smaller (δ c : ℝ) (hd : δ ≠ 0) :
    (Real.sinc (c*δ/2))^2 < (Real.sinh δ/δ)^2 := by
  have hpos : 0 < |δ| := abs_pos.mpr hd
  have hsinh : 1 < |Real.sinh δ/δ| := by
    rw [abs_div, Real.abs_sinh, lt_div_iff₀ hpos, one_mul]
    exact Real.self_lt_sinh_iff.mpr hpos
  have hsinc : |Real.sinc (c*δ/2)| ≤ 1 := by
    by_cases h : c*δ/2 = 0
    · simp [h]
    · rw [Real.sinc_of_ne_zero h, abs_div]
      exact (div_le_iff₀ (abs_pos.mpr h)).2 (by simpa using (Real.abs_sin_le_abs (x := c*δ/2)))
  exact sq_lt_sq.mpr (hsinc.trans_lt hsinh)

/-- The compact and noncompact commutators have opposite signs for real
symmetric directions embedded in the common complex operator algebra. -/
theorem imaginary_bracket_flip (A B : Matrix Triplet Triplet ℂ) :
    (Complex.I • A)*(Complex.I • B)-(Complex.I • B)*(Complex.I • A) = -(A*B-B*A) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, Complex.I_sq, neg_one_smul]
  abel

end SAQG.Quantum
