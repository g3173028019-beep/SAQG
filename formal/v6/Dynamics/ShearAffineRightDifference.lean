import Dynamics.ShearAffinePairExposure
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §15.5 exact difference quotient for a positive affine trace
kernel at arbitrary loaded H. The inequality uses the source's actual
weights, without a measure or name for the varying eigenvectors. -/
namespace SAQG.Full.Dynamics
open Matrix MeasureTheory Set Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator BigOperators Interval ENNReal
noncomputable section
set_option maxHeartbeats 800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def affinePairRightDifference (H A B : @AffinePairMat ι) (ξ r z : ℝ) : ℝ :=
  (affinePairWork H A B ξ (r*z) 1-affinePairWork H A B ξ 0 1)/z

private theorem affine_scalar_pair_quotient {y r z : ℝ} (Y : 0<y) (R : 0≤r) (Z : 0<z) :
    ((y+r*z)⁻¹-y⁻¹)/z= -(r/(y*(y+r*z))) := by
  have P : 0<y+r*z := add_pos_of_pos_of_nonneg Y (mul_nonneg R Z.le)
  field_simp [Y.ne',P.ne',Z.ne']
  ring

theorem affine_pair_right_difference_actual_frame
    (H A B : @AffinePairMat ι) (D : H.PosDef) (ξ r z : ℝ)
    (Q : ξ∈Icc (0:ℝ) 1) (R : 0≤r) (Z : 0<z) :
    let l := D.isHermitian.eigenvalues
    let y := fun i j=>mix ξ (l i) (l j)
    affinePairRightDifference H A B ξ r z =
      -(∑ i,∑ j,affineSourceWeight H A B D i j*(r/(y i j*(y i j+r*z)))) := by
  intro l y
  have Y (i j : ι) : 0<y i j := mix_pos _ _ _ (D.eigenvalues_pos _) (D.eigenvalues_pos _) Q
  unfold affinePairRightDifference
  rw [affine_pair_work_actual_frame H A B D ξ (r*z) Q (mul_nonneg R Z.le) 1,
    affine_pair_work_actual_frame H A B D ξ 0 Q le_rfl 1]
  simp only [pow_one,add_zero]
  rw [←Finset.sum_sub_distrib,Finset.sum_div,←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [←Finset.sum_sub_distrib,Finset.sum_div,←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _=>?_
  change (affineSourceWeight H A B D i j*(y i j+r*z)⁻¹-
      affineSourceWeight H A B D i j*(y i j)⁻¹)/z =
    -(affineSourceWeight H A B D i j*(r/(y i j*(y i j+r*z))))
  rw [←mul_sub,mul_div_assoc,affine_scalar_pair_quotient (Y i j) R Z,mul_neg]

theorem affine_pair_right_difference_actual_domination
    (H A B : @AffinePairMat ι) (D : H.PosDef) (ξ r z : ℝ)
    (Q : ξ∈Icc (0:ℝ) 1) (R : 0≤r) (Z : 0<z)
    (W : ∀ i j,0≤affineSourceWeight H A B D i j) :
    ‖affinePairRightDifference H A B ξ r z‖≤r*affinePairWork H A B ξ 0 2 := by
  let y := fun i j=>mix ξ (D.isHermitian.eigenvalues i) (D.isHermitian.eigenvalues j)
  have Y (i j : ι) : 0<y i j := mix_pos _ _ _ (D.eigenvalues_pos _) (D.eigenvalues_pos _) Q
  rw [affine_pair_right_difference_actual_frame H A B D ξ r z Q R Z,
    affine_pair_work_actual_frame H A B D ξ 0 Q le_rfl 2]
  change ‖-(∑ i,∑ j,affineSourceWeight H A B D i j*(r/(y i j*(y i j+r*z))))‖ ≤
    r*(∑ i,∑ j,affineSourceWeight H A B D i j*(((y i j+0)⁻¹)^2))
  have P (i j : ι) : 0<y i j+r*z := add_pos_of_pos_of_nonneg (Y i j) (mul_nonneg R Z.le)
  rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun i _=>
    Finset.sum_nonneg fun j _=>mul_nonneg (W i j) (div_nonneg R (mul_nonneg (Y i j).le (P i j).le))),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _=>?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _=>?_
  rw [mul_left_comm,add_zero]
  apply mul_le_mul_of_nonneg_left _ (W i j)
  have E : r*(y i j)⁻¹^2=r/(y i j)^2 := by
    field_simp [(Y i j).ne']
  rw [E]
  apply div_le_div_of_nonneg_left R (sq_pos_of_pos (Y i j))
  nlinarith [mul_nonneg (Y i j).le (mul_nonneg R Z.le)]

theorem affine_pair_right_difference_actual_limit
    (H A B : @AffinePairMat ι) (D : H.PosDef) (ξ r : ℝ)
    (Q : ξ∈Icc (0:ℝ) 1) (R : 0≤r) :
    Tendsto (affinePairRightDifference H A B ξ r) (𝓝[>] 0)
      (𝓝 (-(r*affinePairWork H A B ξ 0 2))) := by
  let y := fun i j=>mix ξ (D.isHermitian.eigenvalues i) (D.isHermitian.eigenvalues j)
  let g := fun z=>-(∑ i,∑ j,affineSourceWeight H A B D i j*(r/(y i j*(y i j+r*z))))
  have Y (i j : ι) : 0<y i j := mix_pos _ _ _ (D.eigenvalues_pos _) (D.eigenvalues_pos _) Q
  have CS (s : Finset ι) (F : ι→ℝ→ℝ)
      (T : ∀ i∈s,ContinuousAt (F i) (0:ℝ)) :
      ContinuousAt (fun z=>∑ i∈s,F i z) (0:ℝ) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using (continuousAt_const :
        ContinuousAt (fun _ : ℝ=>(0:ℝ)) (0:ℝ))
    | insert i s N IH =>
      simp only [Finset.sum_insert N]
      exact (T i (Finset.mem_insert_self _ _)).add
        (IH (fun j J=>T j (Finset.mem_insert_of_mem J)))
  have C : ContinuousAt g (0:ℝ) := by
    unfold g
    apply ContinuousAt.neg
    apply CS
    intro i _
    apply CS
    intro j _
    let f := fun z : ℝ=>y i j*(y i j+r*z)
    have F : ContinuousAt f 0 := (show ContinuousAt (fun _ : ℝ=>y i j) 0 from continuousAt_const).mul
      ((show ContinuousAt (fun _ : ℝ=>y i j) 0 from continuousAt_const).add
        ((show ContinuousAt (fun _ : ℝ=>r) 0 from continuousAt_const).mul continuousAt_id))
    have NZ : f 0≠0 := by
      dsimp only [f]
      rw [mul_zero,add_zero]
      exact mul_ne_zero (Y i j).ne' (Y i j).ne'
    exact continuousAt_const.mul ((show ContinuousAt (fun _ : ℝ=>r) 0 from continuousAt_const).div F NZ)
  have D' : g 0= -(r*affinePairWork H A B ξ 0 2) := by
    rw [affine_pair_work_actual_frame H A B D ξ 0 Q le_rfl 2]
    unfold g
    simp only [mul_zero,add_zero]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _=>?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _=>?_
    change affineSourceWeight H A B D i j*(r/(y i j*y i j)) =
      r*(affineSourceWeight H A B D i j*(y i j)⁻¹^2)
    field_simp [(Y i j).ne']
  have U := C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rw [D'] at U
  apply U.congr'
  filter_upwards [self_mem_nhdsWithin] with z Z
  exact (affine_pair_right_difference_actual_frame H A B D ξ r z Q R Z).symm

#print axioms affine_pair_right_difference_actual_frame
#print axioms affine_pair_right_difference_actual_domination
#print axioms affine_pair_right_difference_actual_limit
end
end SAQG.Full.Dynamics
