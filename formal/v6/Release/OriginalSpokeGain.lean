import Release.SpokeExtremizers

/-! Quantitative complex common-spoke obstruction in the physical
weighted form domain. The critical comparison is a necessary
single-transfer constraint, not full scattering crossing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set MeasureTheory
open scoped Interval
namespace SAQG.Release.OriginalSpoke
open SAQG.Release.Angular SAQG.Release.SpokeExtremizers

def occupiedSpokeNorm (h : ℝ→ℂ) : ℝ :=
  axialNorm (fun x=>(h x).re)+axialNorm (fun x=>(h x).im)

private theorem square_integral_nonnegative (r ν : ℝ) (h j : ℝ→ℝ) :
    0≤∫ x in (-1:ℝ)..1,squareResponse r ν x (h x) (j x) := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  have w0 : 0≤1-x^2 := by
    have hu : 0≤(1-x)*(1+x) := mul_nonneg (by linarith [hx.2]) (by linarith [hx.1])
    nlinarith
  unfold squareResponse
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) w0) (sq_nonneg _)) (by norm_num)

theorem original_common_spoke_complex_quantitative_deficit
    (r : ℝ) (h j : ℝ→ℂ)
    (A : Regular r (fun x=>(h x).re) (fun x=>(j x).re))
    (B : Regular r (fun x=>(h x).im) (fun x=>(j x).im)) :
    (4*r*Real.sqrt (1+r^2)-5*r^2)*occupiedSpokeNorm h≤complexMoment r h j := by
  have R := common_spoke_square r (gain r) (fun x=>(h x).re) (fun x=>(j x).re)
    (gain_square r) A.derivative A.minus A.plus A.normInt A.squareInt A.boundaryInt
  have I := common_spoke_square r (gain r) (fun x=>(h x).im) (fun x=>(j x).im)
    (gain_square r) B.derivative B.minus B.plus B.normInt B.squareInt B.boundaryInt
  unfold complexMoment axialMoment occupiedSpokeNorm axialNorm
  rw [R,I,gain_deficit,mul_add]
  linarith [square_integral_nonnegative r (gain r) (fun x=>(h x).re) (fun x=>(j x).re),
    square_integral_nonnegative r (gain r) (fun x=>(h x).im) (fun x=>(j x).im)]

theorem original_common_spoke_equal_gain_strict
    (h j : ℝ→ℂ)
    (A : Regular 1 (fun x=>(h x).re) (fun x=>(j x).re))
    (B : Regular 1 (fun x=>(h x).im) (fun x=>(j x).im))
    (occupied : 0<occupiedSpokeNorm h) :
    (4*Real.sqrt 2-5)*occupiedSpokeNorm h≤complexMoment 1 h j ∧ 0<complexMoment 1 h j := by
  have R := original_common_spoke_complex_quantitative_deficit 1 h j A B
  have T := deficit_positive_below_threshold 1 (by norm_num) (by norm_num)
  have R' : (4*Real.sqrt 2-5)*occupiedSpokeNorm h≤complexMoment 1 h j := by norm_num at R ⊢; exact R
  have T' : 0<4*Real.sqrt 2-5 := by norm_num at T ⊢; exact T
  exact ⟨R',(mul_pos T' occupied).trans_le R'⟩

theorem original_common_spoke_occupied_cancellation_requires_gain
    (r : ℝ) (hr : 0<r) (h j : ℝ→ℂ)
    (A : Regular r (fun x=>(h x).re) (fun x=>(j x).re))
    (B : Regular r (fun x=>(h x).im) (fun x=>(j x).im))
    (occupied : 0<occupiedSpokeNorm h) (cancel : complexMoment r h j≤0) :
    (4:ℝ)/3≤r := by
  by_contra! hc
  exact (mul_pos (deficit_positive_below_threshold r hr hc) occupied).not_ge
    ((original_common_spoke_complex_quantitative_deficit r h j A B).trans cancel)

#print axioms original_common_spoke_complex_quantitative_deficit
#print axioms original_common_spoke_equal_gain_strict
#print axioms original_common_spoke_occupied_cancellation_requires_gain
end SAQG.Release.OriginalSpoke
