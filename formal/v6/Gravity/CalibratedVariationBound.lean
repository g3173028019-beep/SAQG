import Gravity.GlobalVariationBound

/-! The charge weights in the sampled action are not free parameters.  This
bridge carries a uniform estimate on registered area times the genuine test
function to the actual charge-weighted action, using the fixed gain derived
from the common preparation. -/
open SAQG.Gravity

namespace SAQG.Sections.Gravity

theorem sampled_third_from_registered_area
    (R : SampledHistory (K:=ℝ)) (L : LocalChartEstimates R)
    (r A B : ℝ) (hF : 0 ≤ R.F) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (fixed : ∀ n t, (R.mesh n t).hinges = (R.mesh n 0).hinges)
    (sa : ∀ n h, ContDiff ℝ 3 (fun s => R.test n s h*(R.mesh n s).registeredArea h))
    (sd : ∀ n h, ContDiff ℝ 3 (fun t => (R.wedges n t).defect h))
    (ba : ∀ n h t, |t| ≤ r → ∀ j ≤ (3:ℕ),
      |iteratedDeriv j (fun s => R.test n s h*(R.mesh n s).registeredArea h) t| ≤
         A*(L.meshScale n)^2)
    (bd : ∀ n h t, |t| ≤ r → ∀ j ≤ (3:ℕ),
      |iteratedDeriv j (fun s => (R.wedges n s).defect h) t| ≤ B*(L.meshScale n)^2) :
    (∀ n, ContDiff ℝ 3 (R.action n)) ∧
      ∀ n t, |t| ≤ r → |iteratedDeriv 3 (R.action n) t| ≤
        8*((2*R.F*A)*B)*L.countConst := by
  classical
  let W := fun (n : Nat) (h : R.H n) (s : ℝ) => R.test n s h*(R.mesh n s).registeredArea h
  have H (n : Nat) (h : R.H n) :
      R.chargeTest n h = (fun s => (2*R.F)*W n h s) := by
    funext s
    simp only [SampledHistory.chargeTest, W, (R.mesh n s).global_ratio h, R.fixedGain n s]
    ring
  apply sampled_uniform_third R L r (2*R.F*A) B (by positivity) hB fixed _ sd _ bd
  · intro n h
    rw [H]
    exact contDiff_const.mul (sa n h)
  · intro n h t ht j hj
    rw [H, iteratedDeriv_const_mul_field]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*R.F), mul_assoc]
    have c : 0 ≤ 2*R.F := by positivity
    calc
      _ ≤ (2*R.F)*(A*(L.meshScale n)^2) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (ba n h t ht j hj) c
      _ = _ := by ring

#print axioms sampled_third_from_registered_area

end SAQG.Sections.Gravity
