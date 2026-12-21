import Quantum.Section14OrbitObstruction
import Quantum.Section14TraceFreeMeasure
import Quantum.Section14ExpDifferential
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! The exact chart-local isometry bridge required by the last
conclusion of §14. All metrics, lifts and curvature contractions
below use the actual model data. `Section14ChartCurvatureTransfer`
is a named proposition, not an axiom or an assumed theorem of the
section. The proved chart rates, regular frame at calibration, and positive
scaled-contraction sign give the checked part of the source argument.

The raw SPD metric is multiplied by 1/4 in the manuscript's
q^{-1} dq / 2 reading, and the raw compact metric by c^{-2}.
The corresponding contracted curvatures must be compared with
these *positive* constant factors, not with matched magnitudes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix NormedSpace
namespace SAQG.Quantum

abbrev Section14ChartCoord := Fin 5 → ℝ

noncomputable def section14SpatialChartPoint (p : Section14ChartCoord) : Section14RealMatrix :=
  exp ((2:ℝ) • section14SymmTraceFreeMatrix p)

noncomputable def section14SpatialChartRate (p H : Section14ChartCoord) : Section14RealMatrix :=
  section14ExpFD ((2:ℝ) • section14SymmTraceFreeMatrix p) ((2:ℝ) • section14SymmTraceFreeMatrix H)

noncomputable def section14CompactChartPoint (c : ℝ) (p : Section14ChartCoord) :
    Matrix Triplet Triplet ℂ :=
  exp ((Complex.I*(c:ℂ)) • (section14SymmTraceFreeMatrix p).map Complex.ofReal)

noncomputable def section14CompactChartRate (c : ℝ) (p H : Section14ChartCoord) :
    Matrix Triplet Triplet ℂ :=
  section14ExpFD ((Complex.I*(c:ℂ)) • (section14SymmTraceFreeMatrix p).map Complex.ofReal)
    ((Complex.I*(c:ℂ)) • (section14SymmTraceFreeMatrix H).map Complex.ofReal)

private theorem section14SymmetricChart_line (p H : Section14ChartCoord) (t : ℝ) :
    section14SymmTraceFreeMatrix (p+t • H)=
      section14SymmTraceFreeMatrix p+t • section14SymmTraceFreeMatrix H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [section14SymmTraceFreeMatrix,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul] <;> ring

theorem section14ActualSpatialChartRate (p H : Section14ChartCoord) :
    HasDerivAt (fun t : ℝ => section14SpatialChartPoint (p+t • H)) (section14SpatialChartRate p H) 0 := by
  let D := (2:ℝ) • section14SymmTraceFreeMatrix p
  let Z := (2:ℝ) • section14SymmTraceFreeMatrix H
  have he : (fun t : ℝ => section14SpatialChartPoint (p+t • H)) = fun t : ℝ => exp (D+t • Z) := by
    funext t
    unfold section14SpatialChartPoint
    rw [section14SymmetricChart_line]
    congr 1
    simp only [D,Z,smul_add,smul_comm (2:ℝ) t]
  have hL : HasDerivAt (fun t : ℝ => D+t • Z) Z 0 := by
    have hh := ((hasDerivAt_id (0:ℝ)).smul_const Z).const_add D
    rw [one_smul] at hh
    exact hh
  rw [he]
  exact (section14ExpFD_valid D).comp_hasDerivAt_of_eq 0 hL (by simp)

theorem section14ActualCompactChartRate (c : ℝ) (p H : Section14ChartCoord) :
    HasDerivAt (fun t : ℝ => section14CompactChartPoint c (p+t • H))
      (section14CompactChartRate c p H) 0 := by
  let z : ℂ := Complex.I*(c:ℂ)
  let D := z • (section14SymmTraceFreeMatrix p).map Complex.ofReal
  let Z := z • (section14SymmTraceFreeMatrix H).map Complex.ofReal
  have hMap (t : ℝ) : (section14SymmTraceFreeMatrix (p+t • H)).map Complex.ofReal =
      (section14SymmTraceFreeMatrix p).map Complex.ofReal +
        t • (section14SymmTraceFreeMatrix H).map Complex.ofReal := by
    rw [section14SymmetricChart_line]
    ext i j
    simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,Complex.ofReal_add,
      Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]
  have he : (fun t : ℝ => section14CompactChartPoint c (p+t • H)) = fun t : ℝ => exp (D+t • Z) := by
    funext t
    change exp (z • (section14SymmTraceFreeMatrix (p+t • H)).map Complex.ofReal) = _
    rw [hMap]
    congr 1
    simp only [D,Z,smul_add,smul_comm z t]
  have hL : HasDerivAt (fun t : ℝ => D+t • Z) Z 0 := by
    have hh := ((hasDerivAt_id (0:ℝ)).smul_const Z).const_add D
    rw [one_smul] at hh
    exact hh
  rw [he]
  exact ((section14ExpFD_valid D).restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hL (by simp)

noncomputable def section14SpatialChartMetric (p H K : Section14ChartCoord) : ℝ :=
  (1/4)*section14SPDMetric (section14SpatialChartPoint p)
    (section14SpatialChartRate p H) (section14SpatialChartRate p K)

noncomputable def section14CompactChartMetric (c : ℝ) (p H K : Section14ChartCoord) : ℝ :=
  (c^2)⁻¹ * ((section14CompactChartRate c p H)ᴴ * section14CompactChartRate c p K).trace.re

/-- An actual regular local isometry would be a C³ chart bijection preserving
both physical kinetic metrics, not a map of just one measured tensor entry. -/
structure Section14LocalChartIsometry (c : ℝ) (s t : Set Section14ChartCoord)
    (f g : Section14ChartCoord → Section14ChartCoord) : Prop where
  sourceOpen : IsOpen s
  targetOpen : IsOpen t
  toTarget : Set.MapsTo f s t
  toSource : Set.MapsTo g t s
  leftInverse : ∀ p ∈ s, g (f p)=p
  rightInverse : ∀ q ∈ t, f (g q)=q
  smooth : ContDiffOn ℝ 3 f s
  smoothInverse : ContDiffOn ℝ 3 g t
  sourceMetricPositive : ∀ p ∈ s, ∀ H : Section14ChartCoord, H ≠ 0 →
    0 < section14SpatialChartMetric p H H
  targetMetricPositive : ∀ q ∈ t, ∀ H : Section14ChartCoord, H ≠ 0 →
    0 < section14CompactChartMetric c q H H
  preservesPhysicalMetric : ∀ p ∈ s, ∀ H K : Section14ChartCoord,
    section14SpatialChartMetric p H K = section14CompactChartMetric c (f p)
      (fderiv ℝ f p H) (fderiv ℝ f p K)

noncomputable def section14SpatialOrbitTangent (R : Section14RealMatrix) (p H : Section14ChartCoord) :
    Section14RealMatrix := R⁻¹ * section14SpatialChartRate p H * (Rᵀ)⁻¹

noncomputable def section14CompactOrbitTangent (c : ℝ) (G : Matrix Triplet Triplet ℂ)
    (p H : Section14ChartCoord) : Section14RealMatrix :=
  (Gᴴ * section14CompactChartRate c p H * (Gᵀ)ᴴ).map Complex.im

/-- Full tangent coverage and tangency for the actual coordinate rates at the chosen chart point.
These analytic chart conditions are not derived from the statement of a local isometry by definition. -/
def Section14RegularOrbitFramesAt (c : ℝ) (p q : Section14ChartCoord)
    (R : Section14RealMatrix) (G : Matrix Triplet Triplet ℂ) : Prop :=
  R.det=1 ∧ G ∈ Matrix.specialUnitaryGroup Triplet ℂ ∧
    section14SpatialChartPoint p=R*Rᵀ ∧ section14CompactChartPoint c q=G*Gᵀ ∧
    (∀ X : Section14RealMatrix, Xᵀ=X → X.trace=0 → ∃ H : Section14ChartCoord,
      section14SpatialOrbitTangent R p H=X) ∧
    (∀ H : Section14ChartCoord, (section14CompactOrbitTangent c G q H)ᵀ=
      section14CompactOrbitTangent c G q H)

private theorem section14SymmetricChart_zero :
    section14SymmTraceFreeMatrix (0:Section14ChartCoord)=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [section14SymmTraceFreeMatrix]

private theorem section14ExpFD_atZero {K : Type} [RCLike K] (X : Section14Mat K) :
    section14ExpFD 0 X=X := by
  simpa only [NormedSpace.exp_zero,one_mul] using
    section14ExpFD_commuting (0:Section14Mat K) X (Commute.zero_left X)

/-- At the common calibration, the explicit five-coordinate chart really
fills the entire symmetric trace-free real tangent, and its compact
imaginary lift is tangent. This is proved—not supposed in the local
isometry implication at the calibrated identity. -/
theorem section14RegularOrbitFrames_origin (c : ℝ) :
    Section14RegularOrbitFramesAt c 0 0 1 1 := by
  refine ⟨Matrix.det_one,one_mem _,?_,?_,?_,?_⟩
  · simp only [section14SpatialChartPoint,section14SymmetricChart_zero,smul_zero,
      NormedSpace.exp_zero,Matrix.transpose_one,mul_one]
  · simp only [section14CompactChartPoint,section14SymmetricChart_zero,Matrix.map_zero _ Complex.ofReal_zero,
      smul_zero,NormedSpace.exp_zero,Matrix.transpose_one,mul_one]
  · intro X hX hTr
    have hSym : ((1/2:ℝ) • X)ᵀ=(1/2:ℝ) • X := by rw [Matrix.transpose_smul,hX]
    have hTr' : ((1/2:ℝ) • X).trace=0 := by rw [Matrix.trace_smul,hTr,smul_zero]
    obtain ⟨H,hH,_⟩ := section14SymmTraceFreeMatrix_exactlyFive ((1/2:ℝ) • X) hSym hTr'
    refine ⟨H,?_⟩
    simp only [section14SpatialOrbitTangent,section14SpatialChartRate,
      section14SymmetricChart_zero,smul_zero,section14ExpFD_atZero,Matrix.transpose_one,
      inv_one,one_mul,mul_one,hH,smul_smul]
    norm_num
  · intro H
    let X := section14SymmTraceFreeMatrix H
    have hX : Xᵀ=X := (section14SymmTraceFreeMatrix_properties H).1
    have hRate : section14CompactOrbitTangent c 1 0 H=c • X := by
      simp only [section14CompactOrbitTangent,section14CompactChartRate,
        section14SymmetricChart_zero,Matrix.map_zero _ Complex.ofReal_zero,smul_zero,
        section14ExpFD_atZero,Matrix.conjTranspose_one,Matrix.transpose_one,one_mul,mul_one]
      ext i j
      simp [X,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Complex.mul_im,Complex.mul_re]
    rw [hRate,Matrix.transpose_smul,hX]

noncomputable def section14SPDChartContraction (R X Y : Section14RealMatrix) : ℝ :=
  section14SPDMetric (section14RealCongr R 1) (section14SPDOrbitCurvature R X Y Y)
    (section14RealCongr R X)

/-- The exact unproved transfer at lines 4270–4272: establish the intrinsic
curvature contractions of these chart metrics from their computed orbit
representatives, and transport them by the actual derivative of a smooth
metric-preserving chart bijection. The size factors match the printed
kinetic normalization. No theorem in this file asserts this proposition. -/
def Section14ChartCurvatureTransfer : Prop :=
  ∀ (c : ℝ) (s t : Set Section14ChartCoord) (f g : Section14ChartCoord → Section14ChartCoord)
    (p : Section14ChartCoord) (R : Section14RealMatrix) (G : Matrix Triplet Triplet ℂ),
    c ≠ 0 → p ∈ s → Section14LocalChartIsometry c s t f g →
    Section14RegularOrbitFramesAt c p (f p) R G →
    ∀ H K : Section14ChartCoord,
      let X := section14SpatialOrbitTangent R p H
      let Y := section14SpatialOrbitTangent R p K
      let V := section14CompactOrbitTangent c G (f p) (fderiv ℝ f p H)
      let W := section14CompactOrbitTangent c G (f p) (fderiv ℝ f p K)
      (1/4)*section14SPDChartContraction R X Y = (c^2)⁻¹*section14CompactOrbitGauss G V W

theorem section14PositiveScaledOrbitContractions_strict
    (R X Y V W : Section14RealMatrix) (G : Matrix Triplet Triplet ℂ)
    (sR sC : ℝ) (hsR : 0 < sR) (hsC : 0 < sC) (hR : IsUnit R.det) (hG : Gᴴ*G=1)
    (hX : Xᵀ=X) (hY : Yᵀ=Y) (hV : Vᵀ=V) (hW : Wᵀ=W) (hComm : section14Comm X Y ≠ 0) :
    sR*section14SPDMetric (section14RealCongr R 1) (section14SPDOrbitCurvature R X Y Y)
      (section14RealCongr R X) < sC*section14CompactOrbitGauss G V W := by
  rw [section14SPDOrbitCurvature_actual_contraction R X Y hR hX hY,
    section14CompactOrbitGauss_actual G V W hG hV hW]
  have hr := section14FrobSq_pos _ hComm
  have hc := section14FrobSq_nonneg (section14Comm V W)
  have hleft : sR*(-section14FrobSq (section14Comm X Y)/4) < 0 :=
    mul_neg_of_pos_of_neg hsR (div_neg_of_neg_of_pos (by linarith only [hr]) (by norm_num))
  have hright : 0 ≤ sC*(section14FrobSq (section14Comm V W)/4) :=
    mul_nonneg hsC.le (div_nonneg hc (by norm_num))
  exact hleft.trans_le hright

#print axioms section14ActualSpatialChartRate
#print axioms section14ActualCompactChartRate
#print axioms section14RegularOrbitFrames_origin
#print axioms section14PositiveScaledOrbitContractions_strict
end SAQG.Quantum
