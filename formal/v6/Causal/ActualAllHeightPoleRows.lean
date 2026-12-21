import Causal.ActualAllHeightAngleContractions

/-! Exact all-height §12.3 pole Hessian rows on the same real
nonsymmetric embedding. All boundary self-phases remain independent.
The branch witness is an explicit input to the row until its geometric
exterior readback is provided; it is not a Hessian assumption. -/
namespace SAQG.Causal.FacetTransport
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def heightClosedAreaNum (x y : ℝ) (i : Link) : ℝ :=
  realHeightSq x y .old (.shell i)+realHeightSq x y .new (.shell i)-realHeightSq x y .old .new

theorem actual_height_area_num_formula (x y : ℝ) (i : Link) :
    heightClosedAreaNum x y i=2*((sourceReferenceMetricSqRat i:ℝ)-
      (x+y)*(heightLeadReadRat i:ℝ)+heightMetricA*x*y) := by
  cases i <;> norm_num [heightClosedAreaNum,sourceReferenceMetricSqRat,heightLeadReadRat,heightMetricA,
    heightTangent,realHeightSq,realHeightPoint,obliqueReferencePoint,referenceMetric,referenceAlpha,
    obliqueEuclidean,referenceTiltForm] <;> ring

def heightL (x y : ℝ) : ℝ := (sourceReferenceEquatorRat:ℝ)+heightMetricA*x*y
def heightH (x y : ℝ) : ℝ := 2*(sourceReferenceEquatorRat:ℝ)+(sourceReferencePolesRat:ℝ)+3*heightMetricA*x*y

private theorem actual_height_area_num_equator (x y : ℝ) :
    (∑ i : Fin 3, heightClosedAreaNum x y (northEquator i))=6*heightL x y := by
  rw [Fin.sum_univ_three]
  simp only [actual_height_area_num_formula,heightL]
  norm_num [northEquator,sourceReferenceEquatorRat,equatorSum,sourceReferenceMetricSqRat,heightLeadReadRat,
    obliqueReferencePoint,referenceMetric,referenceAlpha,obliqueEuclidean,referenceTiltForm]
  ring

private theorem actual_height_area_num_polar (x y : ℝ) :
    (∑ b : Bool, heightClosedAreaNum x y (starPole b))=4*((sourceReferencePolesRat:ℝ)+heightMetricA*x*y) := by
  simp only [Fintype.sum_bool,actual_height_area_num_formula]
  norm_num [starPole,sourceReferencePolesRat,poleSum,sourceReferenceMetricSqRat,heightLeadReadRat,
    obliqueReferencePoint,referenceMetric,referenceAlpha,obliqueEuclidean,referenceTiltForm]
  ring

private theorem actual_height_closed_area_weight {x y : ℝ} (W : x<y) (h : ClosedHingeIndex) :
    closedArea (heightRegistration x y) h*√(refClosedGapRat h:ℝ)=(y-x)*√referenceCellVolumeSquare/2 := by
  rw [actual_all_height_closed_area_scales W,show (y-x)*closedArea 0 h*√(refClosedGapRat h:ℝ)=
    (y-x)*(closedArea 0 h*√(refClosedGapRat h:ℝ)) by ring,actual_reference_area_volume_factor]
  ring

theorem actual_height_weighted_angle_slope {x y : ℝ} (W : x<y) (b : Bool) (k : Fin 3) (h : ClosedHingeIndex) :
    closedAreaPole (heightRegistration x y) h*closedDefectSlope (heightRegistration x y) (actualHeightControl b k) h =
      -(heightClosedAreaNum x y (closedLink h)*allHeightExpectedBracket x y k h)/
        (8*√referenceCellVolumeSquare*(y-x)^3) := by
  let d := heightRegistration x y
  have N : 0<closedArea d h := actual_closed_area_positive d (actual_all_height_closed_branch W) h
  have G : 0<(refClosedGapRat h:ℝ) := by exact_mod_cast reference_closed_gap_rat_pos h
  have R := actual_all_height_defect_slope W b k h
  have P : 0<referenceCellVolumeSquare := by norm_num [referenceCellVolumeSquare]
  have S : (y-x)^2≠0 := pow_ne_zero _ (sub_pos.2 W).ne'
  have E : closedDefectSlope d (actualHeightControl b k) h =
      -(1/√(refClosedGapRat h:ℝ))*allHeightExpectedBracket x y k h/(y-x)^2 := by
    apply (eq_div_iff S).2
    simpa only [mul_comm] using R
  rw [E]
  unfold closedAreaPole
  simp only [actual_all_height_length_read]
  change heightClosedAreaNum x y (closedLink h)/(16*closedArea d h)*
    (-(1/√(refClosedGapRat h:ℝ))*allHeightExpectedBracket x y k h/(y-x)^2)=_
  calc
    _ = -(heightClosedAreaNum x y (closedLink h)*allHeightExpectedBracket x y k h)/
        (16*(closedArea d h*√(refClosedGapRat h:ℝ))*(y-x)^2) := by
        field_simp [N.ne',(Real.sqrt_pos.2 G).ne',(sub_pos.2 W).ne']
    _ = _ := by
      rw [actual_height_closed_area_weight W h]
      congr 1
      ring

def actualAllHeightPoleRow (x y c : ℝ) (k : Fin 3) : ℝ :=
  if k=0 then -9*c*x*y*heightH x y/(4*√referenceCellVolumeSquare*(y-x)^3) else
  if k=1 then -9*c*y*heightL x y/(8*√referenceCellVolumeSquare*(y-x)^2) else
  9*c*x*heightL x y/(8*√referenceCellVolumeSquare*(y-x)^2)

theorem actual_sum_height_angle_numer (x y : ℝ) (k : Fin 3) :
    (∑ h : ClosedHingeIndex, heightClosedAreaNum x y (closedLink h)*allHeightExpectedBracket x y k h) =
    if k=0 then 18*x*y*heightH x y else
      if k=1 then 9*y*(y-x)*heightL x y else -9*x*(y-x)*heightL x y := by
  rw [Fintype.sum_sum_type]
  fin_cases k <;> norm_num [closedLink,allHeightExpectedBracket]
  · have P := actual_height_area_num_polar x y
    simp only [Fintype.sum_bool] at P
    rw [← add_mul,← Finset.sum_mul,P,actual_height_area_num_equator]
    unfold heightH heightL
    ring
  · rw [← Finset.sum_mul,actual_height_area_num_equator]
    ring
  · rw [← Finset.sum_mul,actual_height_area_num_equator]
    ring

theorem exact_actual_all_height_pole_rows {x y : ℝ} (W : x<y)
    (B : ExteriorBranchAt (heightRegistration x y)) (b : Bool) (c : ℝ)
    (a : RegisteredOpenHinge→ℝ) (k : Fin 3) :
    fderiv ℝ (actualPoleMap c a) (heightRegistration x y) (actualHeightControl b k)=
      actualAllHeightPoleRow x y c k := by
  rw [actual_flat_pole_row_at_strict_lengths _ _ (actual_all_height_closed_branch W) B
    (actual_all_height_closed_defects_zero W)]
  simp only [actual_height_weighted_angle_slope W,← Finset.sum_div,Finset.sum_neg_distrib]
  rw [actual_sum_height_angle_numer]
  have A : √referenceCellVolumeSquare≠0 := (Real.sqrt_pos.2 (by norm_num [referenceCellVolumeSquare])).ne'
  have D : y-x≠0 := (sub_pos.2 W).ne'
  fin_cases k <;> norm_num [actualAllHeightPoleRow]
  all_goals field_simp [A,D]
  ring

#print axioms actual_height_weighted_angle_slope
#print axioms actual_sum_height_angle_numer
#print axioms exact_actual_all_height_pole_rows
end
end SAQG.Causal.FacetTransport
