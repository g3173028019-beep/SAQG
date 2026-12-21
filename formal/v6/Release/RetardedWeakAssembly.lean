import Release.RetardedDirectIntegral

/-! Weak geometric retarded equation on compact resolvent coordinates.
Testing the solution on the resolvent range removes an artificial first
mass-square moment: `r massSq=1-r`. The shared spacetime wave operator acts
on the test data; these bounded functionals are not substituted for the
separate scalar Green existence theorem. -/
namespace SAQG.Release.RetardedDirectIntegral
open MeasureTheory Set
noncomputable section

variable {A U J W : Type*} [MeasurableSpace A]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [CompleteSpace J]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem weak_compact_mass_assembly {μ : Measure A} (r : A→ℝ) (massSq : A→ℝ)
    (u : A→U) (j : A→J) (P Q : U→L[ℝ]W) (S : J→L[ℝ]W)
    (hrg : ∀ᵐ a ∂μ, r a * massSq a = 1-r a)
    (h : ∀ᵐ a ∂μ, P (u a) - massSq a • Q (u a) = S (j a))
    (hu₁ : Integrable (fun a => r a • u a) μ)
    (hu₂ : Integrable (fun a => (1-r a) • u a) μ)
    (hj : Integrable (fun a => r a • j a) μ) :
    P (∫ a, r a • u a ∂μ) - Q (∫ a, (1-r a) • u a ∂μ) =
      S (∫ a, r a • j a ∂μ) := by
  rw [← P.integral_comp_comm hu₁, ← Q.integral_comp_comm hu₂, ← S.integral_comp_comm hj,
    ← integral_sub (P.integrable_comp hu₁) (Q.integrable_comp hu₂)]
  apply integral_congr_ae
  filter_upwards [hrg,h] with a ha hA
  simp only [map_smul]
  rw [← ha,← smul_smul,← smul_sub,hA]

omit [CompleteSpace U] in
theorem compact_mass_unit_interval {μ : Measure A} (r : A→ℝ)
    (hm : AEMeasurable r μ) (hr : ∀ᵐ a ∂μ, r a ∈ Icc (0:ℝ) 1)
    (u : A→U) (hu : Integrable u μ) :
    Integrable (fun a => r a • u a) μ ∧
      Integrable (fun a => (1-r a) • u a) μ := by
  constructor
  · apply hu.norm.mono' (hm.aestronglyMeasurable.smul hu.aestronglyMeasurable)
    filter_upwards [hr] with a ha
    change ‖r a • u a‖≤‖u a‖
    rw [norm_smul,Real.norm_of_nonneg ha.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ha.2
  · apply hu.norm.mono' ((aemeasurable_const.sub hm).aestronglyMeasurable.smul hu.aestronglyMeasurable)
    filter_upwards [hr] with a ha
    change ‖(1-r a) • u a‖≤‖u a‖
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha.1)

#print axioms weak_compact_mass_assembly
#print axioms compact_mass_unit_interval
end
end SAQG.Release.RetardedDirectIntegral
