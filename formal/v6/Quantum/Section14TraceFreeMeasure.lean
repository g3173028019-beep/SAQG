import Quantum.Section14Vertex
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! §14, the determinant-normalized geometric measurement and the
five actual equal-norm directions of one trace-free symmetric
triplet vertex; no copies or new axes are introduced. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix
namespace SAQG.Quantum

private theorem section14_det_unit_line (A : Matrix Triplet Triplet ℝ) :
    HasDerivAt (fun t : ℝ => (1+t • A).det) A.trace 0 := by
  let P := (Matrix.det (1+(Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)).divX.divX
  have h := (((hasDerivAt_id (0:ℝ)).const_mul A.trace).const_add 1).add
    ((P.hasDerivAt (0:ℝ)).mul (hasDerivAt_pow 2 (0:ℝ)))
  convert h using 1
  · funext t
    exact Matrix.det_one_add_smul t A
  · simp

noncomputable def section14NormalizedMetricLine (A : Matrix Triplet Triplet ℝ) (s : ℝ) :
    Matrix Triplet Triplet ℝ :=
  ((1+s • A).det ^ (-1/3:ℝ)) • (1+s • A)

theorem section14NormalizedMetricLine_derivative (A : Matrix Triplet Triplet ℝ) :
    HasDerivAt (section14NormalizedMetricLine A) (traceFree A) 0 := by
  have h₁ : HasDerivAt (fun s : ℝ => (1+s • A).det ^ (-1/3:ℝ)) (-A.trace/3) 0 := by
    have h := (section14_det_unit_line A).rpow_const (p := (-1/3:ℝ)) (by left; simp)
    simp only [zero_smul,add_zero,Matrix.det_one,Real.one_rpow,mul_one] at h
    have he : A.trace * (-1/3:ℝ) = -A.trace/3 := by ring
    rwa [he] at h
  have h₂ : HasDerivAt (fun s : ℝ => 1+s • A) A 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const A).const_add (1:Matrix Triplet Triplet ℝ)
    rw [one_smul] at h
    exact h
  have h := h₁.smul h₂
  simp only [zero_smul,add_zero,Matrix.det_one,Real.one_rpow,one_smul] at h
  have hLine : ((fun s : ℝ => (1+s • A).det ^ (-1/3:ℝ)) •
      (fun s : ℝ => 1+s • A)) = section14NormalizedMetricLine A := by
    funext s
    simp only [Pi.smul_apply',section14NormalizedMetricLine]
  rw [hLine] at h
  simpa only [traceFree,sub_eq_add_neg,neg_div,neg_smul] using h

def section14SymmTraceFreeMatrix (u : Fin 5 → ℝ) : Matrix Triplet Triplet ℝ :=
  !![u 0,u 2,u 3;u 2,u 1,u 4;u 3,u 4,-u 0-u 1]

theorem section14SymmTraceFreeMatrix_properties (u : Fin 5 → ℝ) :
    (section14SymmTraceFreeMatrix u)ᵀ=section14SymmTraceFreeMatrix u ∧
    (section14SymmTraceFreeMatrix u).trace=0 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [Matrix.trace_fin_three]
    change u 0+u 1+(-u 0-u 1)=0
    ring

theorem section14SymmTraceFreeMatrix_exactlyFive (A : Matrix Triplet Triplet ℝ)
    (hA : Aᵀ = A) (hTr : A.trace = 0) :
    ∃! u : Fin 5 → ℝ, section14SymmTraceFreeMatrix u = A := by
  let u : Fin 5 → ℝ := ![A 0 0,A 1 1,A 0 1,A 0 2,A 1 2]
  have hSymm (i j : Triplet) : A j i = A i j :=
    congrArg (fun Q : Matrix Triplet Triplet ℝ => Q i j) hA
  have hLast : -A 0 0-A 1 1 = A 2 2 := by
    rw [Matrix.trace_fin_three] at hTr
    linarith only [hTr]
  have hu : section14SymmTraceFreeMatrix u = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [section14SymmTraceFreeMatrix,u,hLast] <;> first | exact (hSymm _ _).symm | exact hSymm _ _
  refine ⟨u,hu,fun z hz => ?_⟩
  funext i
  have hEq := hz.trans hu.symm
  fin_cases i
  · exact congrArg (fun Q : Matrix Triplet Triplet ℝ => Q 0 0) hEq
  · exact congrArg (fun Q : Matrix Triplet Triplet ℝ => Q 1 1) hEq
  · exact congrArg (fun Q : Matrix Triplet Triplet ℝ => Q 0 1) hEq
  · exact congrArg (fun Q : Matrix Triplet Triplet ℝ => Q 0 2) hEq
  · exact congrArg (fun Q : Matrix Triplet Triplet ℝ => Q 1 2) hEq

theorem section14ActualPhasePair (a b L : ℝ) (A B : Matrix Triplet Triplet ℝ)
    (hab : 0 ≤ a*b) :
    tripletPair (section14PhaseVertex a b L A) (section14PhaseVertex a b L B) =
      (a*b*(L/4)^2)*tripletPair (traceFree A) (traceFree B) := by
  unfold section14PhaseVertex comparisonDisplacement tripletPair
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  linear_combination ((L/4)^2*(traceFree A i j)*(traceFree B i j))*Real.sq_sqrt hab

theorem section14ActualPhaseRatios (a b L : ℝ) (hab : 0 ≤ a*b) :
    let V := section14PhaseVertex a b L
    let w := (a*b*(L/4)^2)*(2/3)
    tripletPair (V diagD) (V diagD)=w ∧
    tripletPair (V diagD) (V diagZ)=(-2)*w ∧
    tripletPair (V diagZ) (V diagZ)=4*w ∧
    tripletPair (V (shear 1)) (V (shear 1))=3*w := by
  obtain ⟨hD,hm,hZ,hH⟩ := triplet_normalization_ratios
  simp only [section14ActualPhasePair a b L _ _ hab,hD,hm,hZ,hH]
  refine ⟨trivial,?_,?_,?_⟩ <;> ring

theorem section14_trace_mode_dark_actual (a b L t : ℝ) :
    section14PhaseVertex a b L (t • (1 : Matrix Triplet Triplet ℝ)) = 0 := by
  simp [section14PhaseVertex,comparisonDisplacement,trace_channel_dark]

/-- A sharing fraction λ replaces the midpoint displacement L/4 by
λL/2 in the actual mass line, not just in the reported density. -/
theorem section14UnequalSharing_actualMassDerivative (a b m L sharing : ℝ)
    (hm : m ≠ 0) (A : Matrix Triplet Triplet ℝ) :
    HasDerivAt (section14LeftRightMass a b m L ((2*sharing) • A))
      (Complex.I • ((2*sharing) • section14PhaseVertex a b L A).map Complex.ofReal) 0 := by
  have hScale : section14PhaseVertex a b L ((2*sharing) • A) =
      (2*sharing) • section14PhaseVertex a b L A := by
    unfold section14PhaseVertex
    rw [section14_comparisonDisplacement_smul,smul_comm]
  simpa only [hScale] using
    section14LeftRightMass_actualDerivative a b m L hm ((2*sharing) • A)

theorem section14_halfVsUnequal_actual_weight (a b L sharing : ℝ) (A B : Matrix Triplet Triplet ℝ)
    (hab : 0 ≤ a*b) :
    tripletPair ((2*sharing) • section14PhaseVertex a b L A) ((2*sharing) • section14PhaseVertex a b L B) =
      4*sharing^2*tripletPair (section14PhaseVertex a b L A) (section14PhaseVertex a b L B) := by
  unfold tripletPair
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring


theorem section14_actual_equal_norm_on_tracefree (a b L : ℝ) (hab : 0 ≤ a*b)
    (A : Matrix Triplet Triplet ℝ) (hTr : A.trace=0) (hNorm : tripletPair A A=1) :
    tripletPair (section14PhaseVertex a b L A) (section14PhaseVertex a b L A) =
      a*b*(L/4)^2 := by
  have hTF : traceFree A=A := by simp [traceFree,hTr]
  rw [section14ActualPhasePair a b L A A hab,hTF,hNorm,mul_one]

theorem section14_absolute_weight_detects_unequal_sharing (sharing w : ℝ)
    (h : 0 ≤ sharing) (hw : w ≠ 0) :
    4*sharing^2*w = w ↔ sharing=1/2 := by
  constructor
  · intro hh
    have he : (4*sharing^2-1)*w=0 := by linear_combination hh
    have hc := (mul_eq_zero.mp he).resolve_right hw
    have hs : (2*sharing-1)*(2*sharing+1)=0 := by linear_combination hc
    have hp : 2*sharing+1 ≠ 0 := by positivity
    have hz := (mul_eq_zero.mp hs).resolve_right hp
    linarith only [hz]
  · intro hh
    rw [hh]
    ring

#print axioms section14NormalizedMetricLine_derivative
#print axioms section14SymmTraceFreeMatrix_exactlyFive
#print axioms section14ActualPhasePair
#print axioms section14ActualPhaseRatios
#print axioms section14_trace_mode_dark_actual
#print axioms section14UnequalSharing_actualMassDerivative
#print axioms section14_halfVsUnequal_actual_weight
#print axioms section14_actual_equal_norm_on_tracefree
#print axioms section14_absolute_weight_detects_unequal_sharing
end SAQG.Quantum
