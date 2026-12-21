import Quantum.Section14ActualMultipliers
import Quantum.Section14CurvatureAlgebra
import Quantum.Section14Remainder

/-! Link the differentiated entries to the total printed trace
readings. Both sum over precisely all ordered (i,j), including
the two occurrences of an off-diagonal symmetric perturbation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm Topology
open Matrix NormedSpace Filter
namespace SAQG.Quantum

noncomputable def section14MetricRawHalfDot (b : Triplet → ℝ) (H : Section14Mat ℝ) :
    Section14Mat ℝ :=
  (1/2:ℝ) • section14ExpFD (diagonal (fun i => 2*b i)) ((2:ℝ) • H)

noncomputable def section14MetricInvRoot (b : Triplet → ℝ) : Section14Mat ℝ :=
  exp (diagonal (fun i => -b i))

theorem section14MetricHalfRate_sandwich (b : Triplet → ℝ) (H : Section14Mat ℝ) :
    section14MetricHalfRate b H =
      section14MetricInvRoot b * section14MetricRawHalfDot b H * section14MetricInvRoot b := by
  simp only [section14MetricHalfRate,section14MetricInvRoot,section14MetricRawHalfDot,
    Matrix.mul_smul,Matrix.smul_mul]

theorem section14MetricInvRoot_sq (b : Triplet → ℝ) :
    section14MetricInvRoot b*section14MetricInvRoot b =
      (exp (diagonal (fun i => 2*b i)) : Section14Mat ℝ)⁻¹ := by
  unfold section14MetricInvRoot
  have he : exp (diagonal (fun i : Triplet => -b i)) * exp (diagonal (fun i : Triplet => -b i)) =
      exp (diagonal (fun i : Triplet => -b i) + diagonal (fun i => -b i)) :=
    (Matrix.exp_add_of_commute _ _ (Commute.refl _)).symm
  rw [he]
  have hD : diagonal (fun i : Triplet => -b i) + diagonal (fun i => -b i) =
      -(diagonal (fun i => 2*b i) : Section14Mat ℝ) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [Matrix.diagonal_apply] <;> ring
    · simp [Matrix.diagonal_apply,hij]
  rw [hD]
  exact Matrix.exp_neg _

theorem section14MetricTrace_same_actual_reading (b : Triplet → ℝ) (H : Section14Mat ℝ) :
    let q := exp (diagonal (fun i => 2*b i)) 
    let W := section14MetricRawHalfDot b H
    ((q⁻¹*W)*(q⁻¹*W)).trace =
      (section14MetricHalfRate b H * section14MetricHalfRate b H).trace := by
  let E := section14MetricInvRoot b
  let W := section14MetricRawHalfDot b H
  change (((exp (diagonal (fun i => 2*b i)))⁻¹*W)*
    ((exp (diagonal (fun i => 2*b i)))⁻¹*W)).trace = _
  rw [← section14MetricInvRoot_sq b,section14MetricHalfRate_sandwich]
  change (((E*E)*W)*((E*E)*W)).trace = ((E*W*E)*(E*W*E)).trace
  have he : ((E*W*E)*(E*W*E)) = (E*W*E*E*W*E) := by noncomm_ring
  rw [he,Matrix.trace_mul_comm (E*W*E*E*W) E]
  congr 1
  noncomm_ring

theorem section14MetricHalfRate_symmetric (b : Triplet → ℝ) (H : Section14Mat ℝ)
    (hH : Hᵀ = H) : (section14MetricHalfRate b H)ᵀ=section14MetricHalfRate b H := by
  ext i j
  change section14MetricHalfRate b H j i = section14MetricHalfRate b H i j
  have hS : H j i=H i j := congrArg (fun Q : Section14Mat ℝ => Q i j) hH
  rw [section14MetricHalfRate_exact,section14MetricHalfRate_exact,hS]
  by_cases h : b i=b j
  · simp [h]
  · rw [if_neg h,if_neg (Ne.symm h),
      show b j-b i = -(b i-b j) by ring,Real.sinh_neg,neg_div_neg_eq]

theorem section14MetricTrace_ordered (b : Triplet → ℝ) (H : Section14Mat ℝ)
    (hH : Hᵀ=H) :
    let q := exp (diagonal (fun i => 2*b i))
    let W := section14MetricRawHalfDot b H
    ((q⁻¹*W)*(q⁻¹*W)).trace =
      ∑ i, ∑ j, (if b i=b j then 1 else Real.sinh (b i-b j)/(b i-b j))^2*(H i j)^2 := by
  have hReading := section14MetricTrace_same_actual_reading b H
  dsimp only at hReading ⊢
  rw [hReading]
  let Y := section14MetricHalfRate b H
  have hS : Yᵀ=Y := section14MetricHalfRate_symmetric b H hH
  change (Y*Y).trace = _
  have hTrace : section14FrobSq Y = (Y*Y).trace :=
    (section14FrobSq_is_trace Y).trans (congrArg (fun Z : Section14Mat ℝ => (Z*Y).trace) hS)
  rw [← hTrace]
  unfold section14FrobSq
  simp only [Y,section14MetricHalfRate_exact,mul_pow]

theorem section14CompactTrace_is_ordered (V : Section14Mat ℂ) :
    (Vᴴ*V).trace.re = ∑ i, ∑ j, ‖V i j‖^2 := by
  unfold Matrix.trace Matrix.diag
  change Complex.reCLM (∑ i : Triplet, ∑ j : Triplet, star (V j i)*V j i) = _
  simp only [map_sum,Complex.reCLM_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

theorem section14CompactTrace_ordered (c : ℝ) (hc : c ≠ 0) (b : Triplet → ℝ)
    (H : Section14Mat ℝ) :
    let V := section14CompactRate c b H
    (Vᴴ*V).trace.re/c^2 =
      ∑ i, ∑ j, (Real.sinc (c*(b i-b j)/2))^2*(H i j)^2 := by
  dsimp only
  rw [section14CompactTrace_is_ordered (section14CompactRate c b H),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun j _ => section14CompactRate_exact c hc b H i j)


/-- Strict difference of the two actual matrix readings for any
excited entry of unequal-eigenvalue axes. At zero coupling the
statement is about the continuously normalized factor, not 0/0. -/
theorem section14ActualNonlinearPair_strict (c : ℝ) (hc : c ≠ 0)
    (b : Triplet → ℝ) (H : Section14Mat ℝ) (i j : Triplet)
    (hGap : b i ≠ b j) (hExcited : H i j ≠ 0) :
    ‖section14CompactRate c b H i j‖^2/c^2 <
      (section14MetricHalfRate b H i j)^2 := by
  rw [section14CompactRate_exact c hc,section14MetricHalfRate_exact,if_neg hGap,mul_pow]
  exact mul_lt_mul_of_pos_right (compact_orientation_strictly_smaller (b i-b j) c (sub_ne_zero.mpr hGap))
    (sq_pos_of_ne_zero hExcited)


theorem section14NormalizedMultiplierLimits (c : ℝ) :
    Tendsto (fun x : ℝ => (section14Sinhc x)^2) (𝓝 0) (𝓝 1) ∧
      Tendsto (fun x : ℝ => (Real.sinc (c*x/2))^2) (𝓝 0) (𝓝 1) := by
  have hs : section14Sinhc = dslope Real.sinh 0 := by
    funext x
    have hh : deriv Real.sinh 0=1 := by simpa using (Real.hasDerivAt_sinh 0).deriv
    simp [section14Sinhc,dslope,Function.update_apply,slope,div_eq_inv_mul,hh]
  have hsC : ContinuousAt section14Sinhc 0 := by
    rw [hs]
    exact continuousAt_dslope_same.mpr (Real.hasDerivAt_sinh 0).differentiableAt
  have hcC : Continuous (fun x : ℝ => c*x/2) := by fun_prop
  have hd : ContinuousAt (fun x : ℝ => Real.sinc (c*x/2)) 0 :=
    (Real.continuous_sinc.comp hcC).continuousAt
  constructor
  · have h := hsC.tendsto.pow 2
    have h0 : section14Sinhc 0=1 := by simp [section14Sinhc]
    rwa [h0,one_pow] at h
  · have h := hd.tendsto.pow 2
    have h0 : Real.sinc (c*0/2)=1 := by simp
    rwa [h0,one_pow] at h

/-- The rotated axes test really changes the strain through a pair of
unequal eigenvalues; the tangent is not an independently postulated shear. -/
noncomputable def section14AxisStrain (S : Section14Mat ℝ) (b : Triplet → ℝ) (s : ℝ) :
    Section14Mat ℝ := exp (s • S)*diagonal b*exp (s • (-S))

theorem section14AxisRotation_orthogonal (S : Section14Mat ℝ) (s : ℝ) (hS : Sᵀ=-S) :
    (exp (s • S))ᵀ * exp (s • S) = 1 := by
  have hT : (exp (s • S))ᵀ = exp (s • (-S)) := by
    have hh := (Matrix.exp_transpose ((s:ℝ) • S)).symm
    rw [Matrix.transpose_smul,hS] at hh
    exact hh
  rw [hT,smul_neg]
  let Z : Section14Mat ℝ := s • S
  change exp (-Z)*exp Z=1
  have hE : exp (-Z) = (exp Z)⁻¹ := Matrix.exp_neg Z
  have hU : IsUnit ((exp Z).det) :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp Z)
  rw [hE]
  exact Matrix.nonsing_inv_mul _ hU

theorem section14AxisStrain_rate (S : Section14Mat ℝ) (b : Triplet → ℝ) :
    HasDerivAt (section14AxisStrain S b) (S*diagonal b-diagonal b*S) 0 := by
  have hS : HasDerivAt (fun s : ℝ => exp (s • S)) S 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using hasDerivAt_exp_smul_const S (0:ℝ)
  have hN : HasDerivAt (fun s : ℝ => exp (s • (-S))) (-S) 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using hasDerivAt_exp_smul_const (-S) (0:ℝ)
  have hEq : section14AxisStrain S b = fun s : ℝ => exp (s • S)*diagonal b*exp (s • (-S)) := rfl
  rw [hEq]
  have h := (hS.mul_const (diagonal b)).fun_mul hN
  simp only [zero_smul,NormedSpace.exp_zero,one_mul,mul_one,mul_neg] at h
  simpa only [sub_eq_add_neg,add_comm] using h

theorem section14AxisTest_actual_strict (c : ℝ) (hc : c ≠ 0)
    (S : Section14Mat ℝ) (b : Triplet → ℝ) (i j : Triplet)
    (hS : Sᵀ=-S) (hGap : b i≠b j) (hAxis : S i j ≠ 0) :
    let H := deriv (section14AxisStrain S b) 0
    Hᵀ=H ∧ ‖section14CompactRate c b H i j‖^2/c^2 < (section14MetricHalfRate b H i j)^2 := by
  dsimp only
  rw [(section14AxisStrain_rate S b).deriv]
  constructor
  · simp only [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.diagonal_transpose,hS,
      mul_neg,neg_mul]
    noncomm_ring
  · apply section14ActualNonlinearPair_strict c hc b _ i j hGap
    simp only [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
    have he : S i j*b j-b i*S i j = S i j*(b j-b i) := by ring
    rw [he]
    exact mul_ne_zero hAxis (sub_ne_zero.mpr hGap.symm)

#print axioms section14MetricTrace_same_actual_reading
#print axioms section14MetricTrace_ordered
#print axioms section14CompactTrace_ordered
#print axioms section14ActualNonlinearPair_strict
#print axioms section14NormalizedMultiplierLimits
#print axioms section14AxisRotation_orthogonal
#print axioms section14AxisStrain_rate
#print axioms section14AxisTest_actual_strict
end SAQG.Quantum
