import Gravity.ProperFaceRebase

/-! Proper-area equality is equality of actual finite pushforward measures,
not merely a numerical equality for unit or smooth tests. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators ContDiff
noncomputable section

def ProperParam.measure {n : ℕ} (P : ProperParam n) : Measure Coord :=
  ENNReal.ofReal P.density • Measure.map P.embed (volume.restrict (solid n))

theorem ProperParam.embed_continuous {n : ℕ} (P : ProperParam n) : Continuous P.embed :=
  continuous_const.add P.tangent.continuous

theorem ProperParam.measure_finite {n : ℕ} (P : ProperParam n) (s : Set Coord) :
    P.measure s≠⊤ := by
  unfold ProperParam.measure
  have h₀ : IsFiniteMeasure (volume.restrict (solid n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (solid_compact n).measure_lt_top⟩
  haveI := h₀
  haveI : IsFiniteMeasure (Measure.map P.embed (volume.restrict (solid n))) :=
    Measure.isFiniteMeasure_map (volume.restrict (solid n)) P.embed
  rw [Measure.smul_apply]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem ProperParam.integral_measure {n : ℕ} (P : ProperParam n)
    (φ : Coord → ℝ) (hφ : Measurable φ) :
    (∫ x, φ x ∂P.measure)=P.testedArea φ := by
  unfold ProperParam.measure ProperParam.testedArea
  rw [integral_smul_measure,ENNReal.toReal_ofReal (show 0≤P.density from Real.sqrt_nonneg _),
    integral_map P.embed_continuous.measurable.aemeasurable hφ.aestronglyMeasurable]
  rfl

theorem ProperParam.same_vertices_measure {n : ℕ} (P Q : ProperParam n)
    (σ : Equiv.Perm (Option (Fin n))) (matchVertex : ∀ i, Q.vertex i=P.vertex (σ i)) :
    Q.measure=P.measure := by
  apply Measure.ext
  intro s hs
  let φ : Coord → ℝ := s.indicator (fun _ => 1)
  have hm : Measurable φ := measurable_const.indicator hs
  have hi := P.same_vertices_proper_test Q σ matchVertex φ
  rw [←Q.integral_measure φ hm,←P.integral_measure φ hm] at hi
  simpa only [φ,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one,
    Measure.real] using
    (ENNReal.toReal_eq_toReal_iff' (Q.measure_finite s) (P.measure_finite s)).mp
      (by simpa only [φ,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one,Measure.real] using hi)

end
end SAQG.Sections.Gravity.ReggeInterpolation
