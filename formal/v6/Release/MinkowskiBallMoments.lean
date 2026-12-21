import Release.MinkowskiCausalVolterra
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Literal spatial 3-ball slices. One coordinate is real, the other
two are the complex Euclidean plane. The Haar-preserving L² product
split, genuine planar disk area and Fubini give exact axial moments. -/
namespace SAQG.Release.MinkowskiSphere
open MeasureTheory Metric Set WithLp
open scoped ENNReal Interval
noncomputable section
set_option maxHeartbeats 1000000

abbrev Space3 := WithLp 2 (ℝ × ℂ)

def axial (x : Space3) : ℝ := x.fst
def ball3 : Set Space3 := closedBall 0 1
def axialInterval : Set ℝ := Icc (-1) 1
def slice (x : ℝ) : Set ℂ := closedBall 0 (Real.sqrt (1-x^2))

theorem ball3_slices (x : ℝ) (y : ℂ) :
    toLp (2:ℝ≥0∞) (x,y)∈ball3 ↔ x∈axialInterval ∧ y∈slice x := by
  simp only [ball3,slice,Metric.mem_closedBall,dist_zero_right]
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,WithLp.prod_norm_sq_eq_of_L2]
  rw [one_pow]
  change ‖x‖^2+‖y‖^2≤1 ↔ x∈Icc (-1:ℝ) 1 ∧ ‖y‖≤√(1-x^2)
  rw [Real.norm_eq_abs,sq_abs]
  constructor
  · intro h
    have hx : x^2≤1 := by nlinarith [sq_nonneg ‖y‖]
    have hxa : |x|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).1 (by rwa [sq_abs,one_pow])
    refine ⟨abs_le.mp hxa,?_⟩
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 (by
      rw [Real.sq_sqrt (sub_nonneg.mpr hx)]
      linarith)
  · rintro ⟨hx,hy⟩
    have hxa : |x|≤1 := abs_le.mpr hx
    have hx2 : x^2≤1 := by
      simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hxa
    have hy2 := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hy
    rw [Real.sq_sqrt (sub_nonneg.mpr hx2)] at hy2
    linarith

theorem slice_volume (x : ℝ) (hx : x∈axialInterval) :
    (volume : Measure ℂ).real (slice x) = Real.pi*(1-x^2) := by
  have hxa : |x|≤1 := abs_le.mpr hx
  have hx2 : x^2≤1 := by simpa only [sq_abs,one_pow] using
    (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hxa
  rw [slice,Measure.real_def,Complex.volume_closedBall,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),Real.sq_sqrt (sub_nonneg.mpr hx2)]
  simp [mul_comm]

def axialBallMoment (n : ℕ) (x : Space3) : ℝ := ball3.indicator (fun y=>axial y^n) x

theorem axialMoment_integrable (n : ℕ) : Integrable (axialBallMoment n) := by
  change Integrable (ball3.indicator (fun x=>axial x^n))
  rw [integrable_indicator_iff (show MeasurableSet ball3 from measurableSet_closedBall)]
  have hc : Continuous (fun x : Space3 => axial x^n) := by
    unfold axial
    exact ((continuous_fst.comp (WithLp.homeomorphProd 2 ℝ ℂ).continuous)).pow n
  exact hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:Space3) 1)

theorem axialSliceMoment (n : ℕ) (x : ℝ) :
    (∫ y : ℂ, axialBallMoment n (toLp (2:ℝ≥0∞) (x,y))) =
      axialInterval.indicator (fun z => Real.pi*((1-z^2)*z^n)) x := by
  by_cases hx : x∈axialInterval
  · have he : (fun y : ℂ => axialBallMoment n (toLp (2:ℝ≥0∞) (x,y))) =
      (slice x).indicator (fun _=>x^n) := by
      funext y
      by_cases hy : y∈slice x <;> simp [axialBallMoment,axial,ball3_slices,hx,hy]
    rw [he,integral_indicator (show MeasurableSet (slice x) from measurableSet_closedBall),setIntegral_const,smul_eq_mul,slice_volume x hx,
      Set.indicator_of_mem hx]
    ring
  · have he : (fun y : ℂ => axialBallMoment n (toLp (2:ℝ≥0∞) (x,y))) = 0 := by
      funext y
      simp [axialBallMoment,ball3_slices,hx]
    simp [he,hx]

theorem ball_axial_moment (n : ℕ) :
    (∫ x in ball3, axial x^n) =
      Real.pi * ∫ z in axialInterval, (1-z^2)*z^n := by
  let L : ℝ × ℂ → Space3 := toLp 2
  have hp : MeasurePreserving L := WithLp.volume_preserving_toLp ℝ ℂ
  have he : MeasurableEmbedding L := (WithLp.homeomorphProd 2 ℝ ℂ).symm.measurableEmbedding
  have hi : Integrable (fun z : ℝ × ℂ => axialBallMoment n (L z)) :=
    (hp.integrable_comp_emb he).2 (axialMoment_integrable n)
  calc
    _ = ∫ x : Space3, axialBallMoment n x :=
      (integral_indicator measurableSet_closedBall).symm
    _ = ∫ z : ℝ × ℂ, axialBallMoment n (L z) :=
      (hp.integral_comp he (axialBallMoment n)).symm
    _ = ∫ x : ℝ, ∫ y : ℂ, axialBallMoment n (L (x,y)) :=
      integral_prod _ hi
    _ = _ := by
      simp only [L,axialSliceMoment]
      rw [integral_indicator (show MeasurableSet axialInterval from measurableSet_Icc),integral_const_mul]

#print axioms ball3_slices
#print axioms ball_axial_moment
end
end SAQG.Release.MinkowskiSphere
