import Dynamics.GuideAbsoluteTest
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace SAQG.Full.Dynamics
noncomputable section
set_option maxHeartbeats 1500000

/-- Unlike the two-station proper work, the Euler log uses only the zero-frequency
compliance of the same measured port. -/
theorem measuredGuide_static_euler_deriv (P : Support ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) (c : ℝ) (hc : -guideF P 0 < c) :
    HasDerivAt (fun d : ℝ => Real.log (1+d*portResponse P 0))
      ((guideF P 0+c)⁻¹) c := by
  let T := portResponse P 0
  have hT : 0 < T := by
    have h := (compressedPort_bound P 0 0 δ (by norm_num) (by norm_num) hδ hg).1
    simpa [T, compressedPort] using h
  have hF : guideF P 0 = T⁻¹ := guideF_matches P 0 (by norm_num)
  have ht : T ≠ 0 := hT.ne'
  have hy : 0 < T⁻¹+c := by rw [hF] at hc; linarith
  have hw : (T⁻¹+c)*T = 1+c*T := by rw [add_mul, inv_mul_cancel₀ ht]
  have hp : 0 < 1+c*T := by
    rw [← hw]
    exact mul_pos hy hT
  have hlin : HasDerivAt (fun d : ℝ => 1+d*T) T c := by
    simpa using ((hasDerivAt_id c).mul_const T).const_add 1
  have h := (Real.hasDerivAt_log hp.ne').comp c hlin
  have hcoef : (1+c*T)⁻¹*T = (guideF P 0+c)⁻¹ := by
    rw [hF, ← hw]
    field_simp [ht, hy.ne']
  exact hcoef ▸ h

#print axioms measuredGuide_static_euler_deriv

end
end SAQG.Full.Dynamics
