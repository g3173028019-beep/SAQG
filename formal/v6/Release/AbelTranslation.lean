import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! Regularity for an Abel integral after moving the square-root cut to a
fixed coordinate. The endpoint singularity is inside an actual Bochner
integral and is integrable, rather than differentiated. -/
namespace SAQG.Release.AbelTranslation
open Set MeasureTheory
open scoped NNReal
noncomputable section
set_option maxHeartbeats 530000

def translatedAbel (g : ℝ → ℝ → ℝ) (R s : ℝ) : ℝ :=
  ∫ h in Ioc (0:ℝ) R, (Real.sqrt h)⁻¹*g s (s-h)

theorem sqrtInv_integrable (R : ℝ) :
    IntegrableOn (fun h : ℝ => (Real.sqrt h)⁻¹) (Ioc 0 R) := by
  by_cases hR : 0 ≤ R
  · have H := intervalIntegral.intervalIntegrable_rpow'
      (a := (0:ℝ)) (b := R) (show -1 < (-1/2:ℝ) by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR] at H
    apply H.congr
    exact (ae_restrict_mem measurableSet_Ioc).mono fun h hh => by
      change h ^ (-1/2:ℝ) = (Real.sqrt h)⁻¹
      rw [Real.sqrt_eq_rpow,← Real.rpow_neg hh.1.le]
      congr 1
      ring
  · rw [Ioc_eq_empty (not_lt_of_ge (le_of_not_ge hR))]
    simp

/-- Pointwise Lipschitz estimate under a common joint Lipschitz bound
for the translated smooth amplitude on the specified compact window.
The square-root factor does not need bounded derivative. -/
theorem translatedAbel_lipschitz (g : ℝ → ℝ → ℝ) (a b R L B : ℝ)
    (hL : 0 ≤ L)
    (hg : ∀ s ∈ Icc a b, Measurable (fun h : ℝ => g s (s-h)))
    (hb : ∀ s ∈ Icc a b, ∀ h ∈ Ioc (0:ℝ) R, |g s (s-h)| ≤ B)
    (hl : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ h ∈ Ioc (0:ℝ) R,
      |g s (s-h)-g t (t-h)| ≤ L*|s-t|) :
    ∃ C : ℝ≥0, LipschitzOnWith C (translatedAbel g R) (Icc a b) := by
  let J := Ioc (0:ℝ) R
  let w := fun h : ℝ => (Real.sqrt h)⁻¹
  have hw : IntegrableOn w J := sqrtInv_integrable R
  have hn (h : ℝ) : 0 ≤ w h := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hnI : 0 ≤ (∫ h in J, w h) := integral_nonneg hn
  have hInt (s : ℝ) (hs : s ∈ Icc a b) :
      IntegrableOn (fun h => w h*g s (s-h)) J := by
    apply (hw.mul_const B).mono'
    · exact (((measurable_id.sqrt).inv).mul (hg s hs)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn h)]
      exact mul_le_mul_of_nonneg_left (hb s hs h hh) (hn h)
  let C : ℝ≥0 := ⟨(∫ h in J, w h)*L,mul_nonneg hnI hL⟩
  refine ⟨C,LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  simp only [Real.dist_eq]
  change |(∫ h in J, w h*g s (s-h))-(∫ h in J, w h*g t (t-h))| ≤
    ((∫ h in J, w h)*L)*|s-t|
  rw [← integral_sub (hInt s hs) (hInt t ht),mul_assoc,← integral_mul_const]
  calc
    _ ≤ ∫ h in J, |w h*g s (s-h)-w h*g t (t-h)| := by
      rw [← Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict J)
          (fun h => w h*g s (s-h)-w h*g t (t-h))
    _ ≤ _ := by
      apply setIntegral_mono_on ((hInt s hs).sub (hInt t ht)).abs
        (hw.mul_const (L*|s-t|)) measurableSet_Ioc
      intro h hh
      change |w h*g s (s-h)-w h*g t (t-h)| ≤ w h*(L*|s-t|)
      rw [← mul_sub,abs_mul,abs_of_nonneg (hn h)]
      exact mul_le_mul_of_nonneg_left (hl s hs t ht h hh) (hn h)

#print axioms sqrtInv_integrable
#print axioms translatedAbel_lipschitz

end
end SAQG.Release.AbelTranslation
