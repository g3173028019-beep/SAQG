import Causal.ActualAllHeightInterior
import Causal.ReferencePoleArithmetic

/-! Each of the six actual registered cell Grams is congruent to the
same cell's fixed reference through the exact tip-line affine matrix.
This explicitly describes the degenerating four-volume in refinement. -/
namespace SAQG.Causal.FacetTransport
open Matrix
open scoped Matrix
noncomputable section
set_option maxHeartbeats 3500000

theorem actual_registered_cell_metric_read (x y : ℝ) (s : Bool×Fin 3) (i j : Fin 4) :
    registeredCellEdgeGram (heightRegistration x y) s i j =
      referenceMetric
        (heightDifference (realHeightPoint x y (registeredCellFrame s i.succ)) (realHeightPoint x y (registeredCellFrame s 0)))
        (heightDifference (realHeightPoint x y (registeredCellFrame s j.succ)) (realHeightPoint x y (registeredCellFrame s 0))) := by
  unfold registeredCellEdgeGram apexGram
  simp only [actual_all_height_length_read]
  exact actual_height_metric_polarization _ _ _ _ _

def actualHeightCellCongruence (x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![y-x,1-x,1-x,1-x; 0,1,0,0; 0,0,1,0; 0,0,0,1]

theorem actual_height_cell_congruence_det (x y : ℝ) :
    (actualHeightCellCongruence x y).det=y-x := by
  have H : (actualHeightCellCongruence x y).IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [actualHeightCellCongruence]
  rw [Matrix.det_of_isUpperTriangular H,Fin.prod_univ_four]
  simp [actualHeightCellCongruence]

theorem actual_height_cell_congruence (x y : ℝ) (s : Bool×Fin 3) :
    registeredCellEdgeGram (heightRegistration x y) s =
      (actualHeightCellCongruence x y)ᵀ * registeredCellEdgeGram 0 s * actualHeightCellCongruence x y := by
  have R := actual_height_registration_reads_concrete .first
  norm_num [chronOld,chronNew] at R
  rw [actual_first_chronological_reference] at R
  rw [show registeredCellEdgeGram 0 s=registeredCellEdgeGram (heightRegistration 1 2) s by rw [R]]
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four,actual_registered_cell_metric_read]
  fin_cases i <;> fin_cases j <;>
    norm_num [actualHeightCellCongruence,registeredCellFrame,realHeightPoint,heightDifference,
      referenceMetric,obliqueEuclidean,referenceTiltForm] <;> ring

theorem actual_height_cell_det_scales (x y : ℝ) (s : Bool×Fin 3) :
    (registeredCellEdgeGram (heightRegistration x y) s).det =
      (y-x)^2*(registeredCellEdgeGram 0 s).det := by
  rw [actual_height_cell_congruence,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,actual_height_cell_congruence_det]
  ring

theorem actual_reference_cell_det_negative (s : Bool×Fin 3) :
    (registeredCellEdgeGram 0 s).det<0 := by
  have W := actual_picked_pair_volume 0 actual_closed_reference_branch actual_exterior_branch_eventually_open.self_of_nhds
    s 3 4 (by decide)
  have ⟨_,_,a,b⟩ := actual_picked_pair_strict 0 actual_closed_reference_branch actual_exterior_branch_eventually_open.self_of_nhds
    s 3 4 (by decide)
  have h := mul_pos b a
  rw [← W] at h
  linarith

theorem actual_all_height_cell_det_negative {x y : ℝ} (H : x<y) (s : Bool×Fin 3) :
    (registeredCellEdgeGram (heightRegistration x y) s).det<0 := by
  rw [actual_height_cell_det_scales]
  exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.2 H) _) (actual_reference_cell_det_negative s)

#print axioms actual_height_cell_congruence
#print axioms actual_height_cell_det_scales
#print axioms actual_all_height_cell_det_negative
end
end SAQG.Causal.FacetTransport
