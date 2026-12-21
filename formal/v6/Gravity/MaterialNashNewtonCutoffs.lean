import Gravity.MaterialNashNewtonCompletion
import Mathlib.Algebra.Order.Floor.Semiring

/-! Two distinct real frequency thresholds in the actual Newton step.
The cutoff bands and exact grade constants are on normalized Haar modes.
Controlling a previous-band iterate uses the actual vanishing coefficients,
not a formal high-norm assumption. -/
noncomputable section
open Finset Filter MeasureTheory UnitAddTorus
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1350000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "T" => Torus ι
local notation "W" => Wave ι

def newtonProject (R : ℝ) (f : C(T,ℂ)) : C(T,ℂ) := torusSmoothCutoff ⌊R-1⌋₊ f

theorem original_real_newton_project_modes (R : ℝ) (H : 1≤R) (f : C(T,ℂ)) (n : W) :
    coeffLin n (newtonProject R f) = if waveWeight n≤R then coeffLin n f else 0 := by
  rw [newtonProject,actual_torus_cutoff_coefficient]
  have I : n∈waveBall ⌊R-1⌋₊ ↔ waveWeight n≤R := by
    rw [mem_waveBall,Nat.le_floor_iff (sub_nonneg.mpr H)]
    unfold waveWeight
    constructor <;> intro G <;> linarith only [G]
  rw [if_congr I rfl rfl]

theorem original_newton_project_gain (R : ℝ) (H : 1≤R) (f : C(T,ℂ)) (F : TorusRapid f)
    (k d : ℕ) :
    torusGrade (k+d) (newtonProject R f)≤R^d*torusGrade k f := by
  have P := torus_cutoff_preserves_rapid ⌊R-1⌋₊ f F (k+d)
  change Summable (torusGradeTerm (k+d) (newtonProject R f)) at P
  unfold torusGrade
  rw [←tsum_mul_left]
  apply P.tsum_le_tsum _ ((F k).mul_left _)
  intro n
  unfold torusGradeTerm
  rw [original_real_newton_project_modes R H f n]
  by_cases h : waveWeight n≤R
  · rw [ite_eq_left h,pow_add,show waveWeight n^k*waveWeight n^d*‖coeffLin n f‖=
        waveWeight n^d*(waveWeight n^k*‖coeffLin n f‖) by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (waveWeight_pos n).le h d) (mul_nonneg (pow_nonneg (waveWeight_pos n).le _) (norm_nonneg _))
  · rw [ite_eq_right h,norm_zero,mul_zero]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans H) _) (mul_nonneg (pow_nonneg (waveWeight_pos n).le _) (norm_nonneg _))

theorem original_newton_project_tail (R : ℝ) (H : 1≤R) (f : C(T,ℂ)) (F : TorusRapid f)
    (k d : ℕ) :
    torusGrade k (f-newtonProject R f)≤torusGrade (k+d) f/R^d := by
  have P := torus_tail_preserves_rapid ⌊R-1⌋₊ f F k
  change Summable (torusGradeTerm k (f-newtonProject R f)) at P
  unfold torusGrade
  rw [←tsum_div_const]
  apply P.tsum_le_tsum _ ((F (k+d)).div_const _)
  intro n
  unfold torusGradeTerm
  rw [map_sub,original_real_newton_project_modes R H f n]
  by_cases h : waveWeight n≤R
  · rw [ite_eq_left h,sub_self,norm_zero,mul_zero]
    exact div_nonneg (mul_nonneg (pow_nonneg (waveWeight_pos n).le _) (norm_nonneg _)) (pow_nonneg (zero_le_one.trans H) _)
  · rw [ite_eq_right h,sub_zero,pow_add]
    apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le H) _)).2
    rw [show waveWeight n^k*waveWeight n^d*‖coeffLin n f‖=
      (waveWeight n^k*‖coeffLin n f‖)*waveWeight n^d by ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans H) (le_of_not_ge h) _) (mul_nonneg (pow_nonneg (waveWeight_pos n).le _) (norm_nonneg _))

def NewtonBand (R : ℝ) (f : C(T,ℂ)) : Prop :=
  ∀ n : W, R<waveWeight n → coeffLin n f=0

theorem original_newton_project_band (R : ℝ) (H : 1≤R) (f : C(T,ℂ)) :
    NewtonBand R (newtonProject R f) := by
  intro n P
  rw [original_real_newton_project_modes R H f n,ite_eq_right P.not_ge]

theorem original_newton_band_add (R : ℝ) (f g : C(T,ℂ))
    (F : NewtonBand R f) (G : NewtonBand R g) : NewtonBand R (f+g) := by
  intro n N
  rw [map_add,F n N,G n N,add_zero]

theorem original_newton_band_mono {R S : ℝ} (O : R≤S) (f : C(T,ℂ)) (F : NewtonBand R f) :
    NewtonBand S f := fun n h=>F n (O.trans_lt h)

theorem original_newton_band_high_from_low (R : ℝ) (_H : 1≤R) (f : C(T,ℂ)) (F : TorusRapid f)
    (B : NewtonBand R f) (k d : ℕ) : torusGrade (k+d) f≤R^d*torusGrade k f := by
  unfold torusGrade
  rw [←tsum_mul_left]
  apply (F (k+d)).tsum_le_tsum _ ((F k).mul_left _)
  intro n
  unfold torusGradeTerm
  by_cases h : waveWeight n≤R
  · rw [pow_add,show waveWeight n^k*waveWeight n^d*‖coeffLin n f‖=
        waveWeight n^d*(waveWeight n^k*‖coeffLin n f‖) by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (waveWeight_pos n).le h d) (mul_nonneg (pow_nonneg (waveWeight_pos n).le _) (norm_nonneg _))
  · rw [B n (lt_of_not_ge h),norm_zero,mul_zero,mul_zero,mul_zero]

theorem original_newton_partial_sum_in_previous_band (S : ℕ→ℝ) (H : ∀ j,1≤S j)
    (M : Monotone S) (v : ℕ→C(T,ℂ)) (k : ℕ) :
    NewtonBand (S k) (∑ j∈range (k+1),newtonProject (S j) (v j)) := by
  intro n N
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j J
  exact original_newton_band_mono (M (by simpa only [mem_range,Nat.lt_succ_iff] using J))
    _ (original_newton_project_band (S j) (H j) (v j)) n N

#print axioms original_real_newton_project_modes
#print axioms original_newton_project_gain
#print axioms original_newton_project_tail
#print axioms original_newton_band_high_from_low
#print axioms original_newton_partial_sum_in_previous_band
end SAQG.Sections.Gravity.MaterialNash
