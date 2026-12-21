import Quantum.Section14CurvatureAlgebra
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Actual homogeneous metric connection and actual compact normal
acceleration in §14. The real SPD metric uses the local inverse
matrix; the compact metric is the Frobenius pullback of the genuine
symmetric-unitary exponential. Curvature here is pointed at the
common calibrated identity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix NormedSpace
namespace SAQG.Quantum

noncomputable def section14SPDMetric (Q X Y : Section14RealMatrix) : ℝ :=
  ((Q⁻¹*X)*(Q⁻¹*Y)).trace

noncomputable def section14SPDChristoffel (Q X Y : Section14RealMatrix) : Section14RealMatrix :=
  (-1/2:ℝ) • (X*Q⁻¹*Y+Y*Q⁻¹*X)

theorem section14SPDChristoffel_torsionFree (Q X Y : Section14RealMatrix) :
    section14SPDChristoffel Q X Y = section14SPDChristoffel Q Y X := by
  simp only [section14SPDChristoffel,add_comm]

theorem section14SPDChristoffel_identity_rate (W X Y : Section14RealMatrix) :
    HasDerivAt (fun t : ℝ => section14SPDChristoffel (exp (t • W)) X Y)
      ((1/2:ℝ) • (X*W*Y+Y*W*X)) 0 := by
  have hI : HasDerivAt (fun t : ℝ => exp (t • (-W))) (-W) 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using hasDerivAt_exp_smul_const (-W) (0:ℝ)
  have hL := (hI.const_mul X).mul_const Y
  have hR := (hI.const_mul Y).mul_const X
  have hS := (hL.fun_add hR).const_smul (-1/2:ℝ)
  have hE : (fun t : ℝ => section14SPDChristoffel (exp (t • W)) X Y) =
    (fun t : ℝ => (-1/2:ℝ) • (X*exp (t • (-W))*Y+Y*exp (t • (-W))*X)) := by
    funext t
    have hInv : (exp (t • W))⁻¹ = exp (t • (-W)) := by
      rw [smul_neg]
      exact (Matrix.exp_neg _).symm
    simp only [section14SPDChristoffel,hInv]
  rw [hE]
  have hCoeff : (-1/2:ℝ) • (X*(-W)*Y+Y*(-W)*X) =
      (1/2:ℝ) • (X*W*Y+Y*W*X) := by
    simp only [mul_neg,neg_mul,← neg_add,smul_neg,← neg_smul]
    norm_num
  rw [← hCoeff]
  exact hS

theorem section14SPDMetric_actual_directional_rate (W X Y : Section14RealMatrix) :
    HasDerivAt (fun t : ℝ => section14SPDMetric (exp (t • W)) X Y)
      (-((W*X)*Y+X*(W*Y)).trace) 0 := by
  let trL := (Matrix.traceLinearMap Triplet ℝ ℝ).toContinuousLinearMap
  have hI : HasDerivAt (fun t : ℝ => exp (t • (-W))) (-W) 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using hasDerivAt_exp_smul_const (-W) (0:ℝ)
  have hP := (hI.mul_const X).fun_mul (hI.mul_const Y)
  have hC := trL.hasFDerivAt.comp_hasDerivAt (0:ℝ) hP
  have hE : (fun t : ℝ => section14SPDMetric (exp (t • W)) X Y) =
    (fun t : ℝ => ((exp (t • (-W))*X)*(exp (t • (-W))*Y)).trace) := by
    funext t
    have hInv : (exp (t • W))⁻¹ = exp (t • (-W)) := by
      rw [smul_neg]
      exact (Matrix.exp_neg _).symm
    simp only [section14SPDMetric,hInv]
  rw [hE]
  have hRaw : HasDerivAt (fun t : ℝ => trL ((exp (t • (-W))*X)*(exp (t • (-W))*Y)))
      (trL (-((W*X)*Y+X*(W*Y)))) 0 := by
    simpa only [Function.comp_def,zero_smul,NormedSpace.exp_zero,one_mul,mul_one,neg_mul,mul_neg,← neg_add] using hC
  rw [map_neg] at hRaw
  exact hRaw

theorem section14SPDMetric_compatible_identity (W X Y : Section14RealMatrix) :
    HasDerivAt (fun t : ℝ => section14SPDMetric (exp (t • W)) X Y)
      (section14SPDMetric 1 (section14SPDChristoffel 1 W X) Y+
        section14SPDMetric 1 X (section14SPDChristoffel 1 W Y)) 0 := by
  have h := section14SPDMetric_actual_directional_rate W X Y
  have he : -((W*X)*Y+X*(W*Y)).trace =
      section14SPDMetric 1 (section14SPDChristoffel 1 W X) Y+
        section14SPDMetric 1 X (section14SPDChristoffel 1 W Y) := by
    simp only [section14SPDMetric,section14SPDChristoffel,inv_one,one_mul,mul_one,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,add_mul,mul_add,Matrix.trace_add,
      ← mul_assoc]
    rw [Matrix.trace_mul_cycle X Y W]
    ring
  rwa [he] at h

noncomputable def section14SPDCurvatureIdentity (X Y Z : Section14RealMatrix) :
    Section14RealMatrix :=
  deriv (fun t : ℝ => section14SPDChristoffel (exp (t • X)) Y Z) 0 -
    deriv (fun t : ℝ => section14SPDChristoffel (exp (t • Y)) X Z) 0+
    section14SPDChristoffel 1 X (section14SPDChristoffel 1 Y Z) -
    section14SPDChristoffel 1 Y (section14SPDChristoffel 1 X Z)

theorem section14SPDCurvatureIdentity_actual (X Y Z : Section14RealMatrix) :
    section14SPDCurvatureIdentity X Y Z =
      (-1/4:ℝ) • section14Comm (section14Comm X Y) Z := by
  unfold section14SPDCurvatureIdentity
  rw [(section14SPDChristoffel_identity_rate X Y Z).deriv,
    (section14SPDChristoffel_identity_rate Y X Z).deriv]
  simp only [section14SPDChristoffel,inv_one,mul_one,one_mul,
    section14Comm,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,sub_mul,mul_sub,
    ← mul_assoc,smul_add,smul_sub,smul_smul]
  module

theorem section14SPD_actual_pointwise_curvature (X Y : Section14RealMatrix)
    (hX : Xᵀ=X) (hY : Yᵀ=Y) :
    section14SPDMetric 1 (section14SPDCurvatureIdentity X Y Y) X =
      -section14FrobSq (section14Comm X Y)/4 := by
  rw [section14SPDCurvatureIdentity_actual]
  simp only [section14SPDMetric,inv_one,one_mul,Matrix.smul_mul,Matrix.trace_smul,
    smul_eq_mul,section14_doubleComm_contraction X Y hX hY]
  ring

noncomputable def section14CompactRay (X : Section14RealMatrix) (t : ℝ) :
    Matrix Triplet Triplet ℂ :=
  exp (t • (Complex.I • X.map Complex.ofReal))

theorem section14CompactRay_acceleration (X : Section14RealMatrix) :
    HasDerivAt (deriv (section14CompactRay X)) ((-(X*X)).map Complex.ofReal) 0 := by
  let Z : Matrix Triplet Triplet ℂ := Complex.I • X.map Complex.ofReal
  have hD : deriv (section14CompactRay X) = fun t : ℝ => exp (t • Z)*Z := by
    funext t
    exact (hasDerivAt_exp_smul_const Z t).deriv
  rw [hD]
  have hE : Z*Z = (-(X*X)).map Complex.ofReal := by
    simp only [Z,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_one_smul]
    have hm : (X*X).map Complex.ofReal = X.map Complex.ofReal*X.map Complex.ofReal := by
      ext i j
      exact RingHom.map_matrix_mul X X i j Complex.ofRealHom
    rw [← hm]
    ext i j
    simp
  have h0 : HasDerivAt (fun t : ℝ => exp (t • Z)) Z 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using hasDerivAt_exp_smul_const Z (0:ℝ)
  rw [← hE]
  exact h0.mul_const Z

noncomputable def section14CompactRealNormal (X : Section14RealMatrix) : Section14RealMatrix :=
  (deriv (deriv (section14CompactRay X)) 0).map Complex.re

theorem section14CompactRealNormal_actual (X : Section14RealMatrix) :
    section14CompactRealNormal X = -(X*X) := by
  unfold section14CompactRealNormal
  rw [(section14CompactRay_acceleration X).deriv]
  ext i j
  simp

theorem section14CompactSecondForm_actual (X Y : Section14RealMatrix) :
    (1/2:ℝ) • (section14CompactRealNormal (X+Y)-
      section14CompactRealNormal X-section14CompactRealNormal Y) =
      section14CompactSecondForm X Y := by
  simp only [section14CompactRealNormal_actual,section14CompactSecondForm]
  have he : -((X+Y)*(X+Y))-(-(X*X))-(-(Y*Y)) = -(X*Y+Y*X) := by noncomm_ring
  rw [he,smul_neg,← neg_smul]
  norm_num


noncomputable def section14CompactMeasuredSecondForm (X Y : Section14RealMatrix) : Section14RealMatrix :=
  (1/2:ℝ) • (section14CompactRealNormal (X+Y)-
    section14CompactRealNormal X-section14CompactRealNormal Y)

noncomputable def section14CompactGaussIdentity (X Y : Section14RealMatrix) : ℝ :=
  (section14CompactMeasuredSecondForm X X*section14CompactMeasuredSecondForm Y Y).trace -
    (section14CompactMeasuredSecondForm X Y*section14CompactMeasuredSecondForm X Y).trace

theorem section14Compact_actual_pointwise_Gauss (X Y : Section14RealMatrix)
    (hX : Xᵀ=X) (hY : Yᵀ=Y) :
    section14CompactGaussIdentity X Y = section14FrobSq (section14Comm X Y)/4 := by
  unfold section14CompactGaussIdentity section14CompactMeasuredSecondForm
  simp only [section14CompactSecondForm_actual]
  exact section14_compactGauss_contraction X Y hX hY

theorem section14_no_pointwise_curvatureMatching
    (Φ : Section14RealMatrix → Section14RealMatrix)
    (hS : ∀ X, Xᵀ=X → (Φ X)ᵀ=Φ X)
    (hMatch : ∀ X Y, Xᵀ=X → Yᵀ=Y → X.trace=0 → Y.trace=0 →
      section14SPDMetric 1 (section14SPDCurvatureIdentity X Y Y) X =
        section14CompactGaussIdentity (Φ X) (Φ Y)) : False := by
  obtain ⟨X,Y,hX,hY,hXt,hYt,hC⟩ := section14_noncommutingWitness
  have hh := hMatch X Y hX hY hXt hYt
  rw [section14SPD_actual_pointwise_curvature X Y hX hY,
    section14Compact_actual_pointwise_Gauss (Φ X) (Φ Y) (hS X hX) (hS Y hY)] at hh
  have hF := section14FrobSq_pos _ hC
  have hP := section14FrobSq_nonneg (section14Comm (Φ X) (Φ Y))
  linarith only [hh,hF,hP]

#print axioms section14SPDMetric_compatible_identity
#print axioms section14SPDCurvatureIdentity_actual
#print axioms section14SPD_actual_pointwise_curvature
#print axioms section14CompactRay_acceleration
#print axioms section14CompactSecondForm_actual
#print axioms section14Compact_actual_pointwise_Gauss
#print axioms section14_no_pointwise_curvatureMatching
end SAQG.Quantum
