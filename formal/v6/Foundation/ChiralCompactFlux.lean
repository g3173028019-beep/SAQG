import Foundation.VariableAuxiliaryStrip

/-! Actual compact null-strip chiral-flux conservation in the source's
free ungauged bulk. This computes the field equation from the checked
WZW variational coefficient and the actual auxiliary null metric.
It does not assume the desired chirality or apply it to seams with a
gauge connection or to the simultaneous gravitational Cauchy system. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ungaugedChart : ChartConnection E := fun _ _ => 0

def regularNullAuxiliary : Sym2 ℝ := ⟨0,-1,0⟩

def nullKineticCoefficients (σ : ℝ) : Sym2 ℝ := ⟨0,σ,0⟩

theorem regularNullAuxiliary_det : regularNullAuxiliary.det = -1 := by
  norm_num [regularNullAuxiliary,SAQG.Foundation.Sym2.det]

theorem auxKineticValues_regularNull (T κ : ℝ) :
    auxKineticValues T κ regularNullAuxiliary = nullKineticCoefficients (T*κ) := by
  norm_num [auxKineticValues,auxiliaryInverse,regularNullAuxiliary_det,regularNullAuxiliary,
    nullKineticCoefficients,SAQG.Foundation.Sym2.det] <;> ring

theorem ungauged_covariantCurrent (U : SmoothSU3 E) (x a : E) :
    covariantCurrent ungaugedChart U x a = current U x a := by
  rw [covariantCurrent_split]
  simp [ungaugedChart]

theorem ungauged_covD (f : E → Mat3) (x a : E) :
    covD ungaugedChart f x a = dM f x a := by
  simp [covD,ungaugedChart,comm]

theorem ungauged_curvature (x a b : E) : connectionCurvature ungaugedChart x a b = 0 := by
  simp [connectionCurvature,ungaugedChart,comm,dM_constant]

theorem ungauged_nullKineticCovDiv (U : SmoothSU3 E) (σ : ℝ) (x a b : E) :
    faceKineticCovDiv U ungaugedChart (nullKineticCoefficients σ) x a b =
      σ • (dcurrent U x a b+dcurrent U x b a) := by
  have hp (p q : E) :
      faceMomentumAlong U ungaugedChart (nullKineticCoefficients σ) p q =
        fun y => σ • current U y q := by
    funext y
    simp only [faceMomentumAlong,compactKineticMomentum,nullKineticCoefficients,
      ungauged_covariantCurrent,zero_smul,zero_add]
  have hs : swapFaceCoefficients (nullKineticCoefficients σ) = nullKineticCoefficients σ := rfl
  rw [faceKineticCovDiv,ungauged_covD,ungauged_covD,hs,hp a b,hp b a,
    dM_const_smul _ ((current_contDiff_one U b).differentiable (by decide) x),
    dM_const_smul _ ((current_contDiff_one U a).differentiable (by decide) x)]
  exact (smul_add _ _ _).symm

/-- One sign of the chosen WZ orientation makes the left current
constant across the right characteristic. The other current
satisfies its Maurer–Cartan transport equation. -/
theorem ungauged_nullCompactFieldCoefficient (U : SmoothSU3 E) (σ : ℝ) (x a b : E) :
    localCompactFieldCoefficient U ungaugedChart (nullKineticCoefficients σ) (σ/3) x a b =
      -((2*σ) • dcurrent U x b a) := by
  unfold localCompactFieldCoefficient
  rw [ungauged_nullKineticCovDiv]
  simp only [faceWZFieldCore,ungauged_covariantCurrent,ungauged_curvature,sub_zero]
  rw [show vectorAd (inverseGauge U) x (0 : Mat3) = 0 by simp [vectorAd],
    sub_zero,show 3*(σ/3)=σ by ring,← smul_add]
  have hh : dcurrent U x a b+dcurrent U x b a+comm (current U x a) (current U x b) =
      (2:ℝ) • dcurrent U x b a := by
    rw [two_smul]
    linear_combination (norm := abel) maurerCartan U x a b
  rw [hh,smul_smul,mul_comm σ]

theorem ungauged_nullCompactFieldCoefficient_reverse (U : SmoothSU3 E) (σ : ℝ) (x a b : E) :
    localCompactFieldCoefficient U ungaugedChart (nullKineticCoefficients σ) (-(σ/3)) x a b =
      -((2*σ) • dcurrent U x a b) := by
  unfold localCompactFieldCoefficient
  rw [ungauged_nullKineticCovDiv]
  simp only [faceWZFieldCore,ungauged_covariantCurrent,ungauged_curvature,sub_zero]
  rw [show vectorAd (inverseGauge U) x (0 : Mat3) = 0 by simp [vectorAd],sub_zero,
    show 3*(-(σ/3))=-σ by ring,neg_smul,← sub_eq_add_neg,← smul_sub]
  have hh : dcurrent U x a b+dcurrent U x b a-comm (current U x a) (current U x b) =
      (2:ℝ) • dcurrent U x a b := by
    rw [two_smul]
    linear_combination (norm := abel) -(maurerCartan U x a b)
  rw [hh,smul_smul,mul_comm σ]

noncomputable def compactNullFlux (U : SmoothSU3 E) (σ : ℝ) (a x : E) : ℝ :=
  σ*cutTracePair (current U x a) (current U x a)

theorem compactNullFlux_derivative (U : SmoothSU3 E) (σ : ℝ) (x a b : E) :
    dR (compactNullFlux U σ a) x b =
      (2*σ)*cutTracePair (current U x a) (dcurrent U x b a) := by
  have h := (current_contDiff_one U a).differentiable (by decide) x
  unfold compactNullFlux
  rw [dR_const_mul _ (cutTracePair_diff h h),cutTracePair_derivative h h,
    cutTracePair_comm (dM (fun y => current U y a) x b) (current U x a)]
  unfold dcurrent
  ring

theorem cutTracePair_compactNormal_comm_cancel (J L : Mat3) : cutTracePair J (comm L J) = 0 := by
  rw [cutTracePair_comm,cutTracePair_comm_move]
  simp [cutTracePair,comm]

theorem ungauged_nullCompactChiralFlux_onShell (U : SmoothSU3 E) (σ : ℝ) (hσ : σ ≠ 0) (x a b : E)
    (hE : localCompactFieldCoefficient U ungaugedChart (nullKineticCoefficients σ) (σ/3) x a b = 0) :
    dcurrent U x b a = 0 ∧
      dR (compactNullFlux U σ a) x b = 0 ∧ dR (compactNullFlux U σ b) x a = 0 := by
  rw [ungauged_nullCompactFieldCoefficient,neg_eq_zero] at hE
  have hz := (smul_eq_zero.mp hE).resolve_left (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hσ)
  have hv := maurerCartan U x a b
  rw [hz,sub_zero] at hv
  refine ⟨hz,?_,?_⟩
  · rw [compactNullFlux_derivative,hz]
    simp [cutTracePair]
  · rw [compactNullFlux_derivative,hv]
    rw [show cutTracePair (current U x b) (-comm (current U x a) (current U x b)) =
        -cutTracePair (current U x b) (comm (current U x a) (current U x b)) by simp [cutTracePair],
      cutTracePair_compactNormal_comm_cancel,neg_zero,mul_zero]

theorem ungauged_actualNullFlux_onShell (U : SmoothSU3 E)
    (T κ k ℏ : ℝ) (hTκ : T*κ = k*ℏ/(4*Real.pi)) (hload : T*κ ≠ 0) (x a b : E)
    (hE : localCompactFieldCoefficient U ungaugedChart (auxKineticValues T κ regularNullAuxiliary)
      (k*ℏ/(12*Real.pi)) x a b = 0) :
    dcurrent U x b a = 0 ∧
      dR (compactNullFlux U (T*κ) a) x b = 0 ∧
      dR (compactNullFlux U (T*κ) b) x a = 0 := by
  have hW : k*ℏ/(12*Real.pi) = (T*κ)/3 := by
    rw [hTκ]
    field_simp [Real.pi_ne_zero] <;> ring
  rw [auxKineticValues_regularNull,hW] at hE
  exact ungauged_nullCompactChiralFlux_onShell U (T*κ) hload x a b hE

end SAQG.Foundation.WessZumino
