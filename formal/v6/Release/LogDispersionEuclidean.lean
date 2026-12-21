import Release.LogDispersion
import Mathlib.Tactic

/-! Euclidean-axis transfer for both displayed scalar versions of rev:log. -/
namespace SAQG.Release.LogDispersionEuclidean
open Complex Set Filter MeasureTheory
open MetricContinuum LogDispersion
open scoped Topology

/-- The scalar Euclidean evaluation of the exact same subtracted
transform, not a substitute kernel. -/
theorem phase_cauchy_euclidean (ξ : ℝ → ℝ) (a x : ℝ) :
    phaseCauchy ξ a (x:ℂ) =
      (↑(-(∫ t in Ioi a, x*ξ t/(t*(t+x)))):ℂ) := by
  unfold phaseCauchy
  calc (∫ t in Ioi a, phaseKernel ξ (x:ℂ) t) =
      ∫ t in Ioi a, (↑(-(x*ξ t/(t*(t+x)))):ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        simp [phaseKernel, neg_div, neg_mul]
    _ = _ := by
      simpa only [integral_neg] using
        (integral_complex_ofReal (μ := volume.restrict (Ioi a))
          (f := fun t : ℝ => -(x*ξ t/(t*(t+x)))))

/-- Both displayed Euclidean spectral identities in rev:log follow
when the established lower-half-plane law is matched to the real
evaluations by their one-sided continuity. That matching, and existence
of the physical curved-space trace, are not silently assumed proved. -/
theorem euclidean_two_log_forms (P : Measure ℝ) (ξ ξ' : ℝ → ℝ) (a x : ℝ)
    (ha : 0 < a) (hx : 0 ≤ x) (hm : Measurable ξ) (hzero : ξ a = 0)
    (hξ : ∀ t ≥ a, 0 ≤ ξ t ∧ ξ t ≤ 1) (hd : ∀ t ≥ a, HasDerivAt ξ (ξ' t) t)
    (hI : IntegrableOn (fun t => logKernel x t*ξ' t) (Ioi a))
    (hLaw : SubtractedLogLaw P ξ a)
    (hL : Tendsto (fun ε : ℝ => Complex.log (clampedResponse P (lowerPoint (-x) ε)))
      (𝓝[>] (0:ℝ)) (𝓝 (Complex.log (clampedResponse P (x:ℂ)))))
    (hA : Tendsto (fun ε : ℝ => phaseCauchy ξ a (lowerPoint (-x) ε))
      (𝓝[>] (0:ℝ)) (𝓝 (phaseCauchy ξ a (x:ℂ)))) :
    Complex.log (clampedResponse P (x:ℂ)) = (↑(-(∫ t in Ioi a, x*ξ t/(t*(t+x)))):ℂ) ∧
      Complex.log (clampedResponse P (x:ℂ)) = (↑(-(∫ t in Ioi a, logKernel x t*ξ' t)):ℂ) := by
  have hAE : (fun ε : ℝ => Complex.log (clampedResponse P (lowerPoint (-x) ε))) =ᶠ[𝓝[>] (0:ℝ)]
      (fun ε : ℝ => phaseCauchy ξ a (lowerPoint (-x) ε)) := by
    filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin] with ε hε
    apply hLaw
    change (lowerPoint (-x) ε).im < 0
    simpa [lowerPoint, Complex.mul_im] using (neg_lt_zero.mpr hε)
  have : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have h := tendsto_nhds_unique hL (hA.congr' hAE.symm)
  rw [phase_cauchy_euclidean] at h
  refine ⟨h, ?_⟩
  rw [euclidean_phase_by_parts ξ ξ' a x ha hx hm hzero hξ hd hI] at h
  exact h

#print axioms phase_cauchy_euclidean
#print axioms euclidean_two_log_forms


end SAQG.Release.LogDispersionEuclidean
