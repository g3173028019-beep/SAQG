import Release.Section35MassFamilyObservation
import Release.Section35WeakSpectralGreenTests

/-! Mass-uniform compact observation of the external scalar Green family
makes exactly the original two tested integrals finite on the actual
centre spectral measure. No point evaluation bound or first mass
moment is used here. -/
namespace SAQG.Release.Section35
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
open SAQG.Release.CentreFibreMeasure SAQG.Release.RetardedDirectIntegral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000

variable {U H : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem compact_energy_observer_integrable
    {T K B Bdiff : ℝ} (D : MassObservationEnergy U T K B Bdiff)
    (hT : 0≤T) (hK : 0≤K) (hB : 0≤B) (hBd : 0≤Bdiff)
    (R : H→L[ℂ]H) (hR : IsSelfAdjoint R) (_HR : spectrum ℝ R⊆Icc 0 1)
    (u : H) (ell : U→L[ℝ]ℝ) :
    Integrable (compactScalarTest R (fun m=>ell (D.extendedResponse m)))
      (vectorMeasure R hR u) := by
  let f := compactScalarTest R (fun m=>ell (D.extendedResponse m))
  let A := Real.sqrt (gronwallBound 0 K B T)
  have C : ∀ m,‖D.extendedResponse m‖≤A :=
    (original_mass_observation_uniform_and_lipschitz D hT hK hB hBd).1
  have hdom (m : ℝ) : ‖ell (D.extendedResponse m)‖≤‖ell‖*A :=
    (ell.le_opNorm _).trans (mul_le_mul_of_nonneg_left (C m) (norm_nonneg _))
  have hsm : StronglyMeasurable (fun m=>ell (D.extendedResponse m)) :=
    ell.continuous.comp_stronglyMeasurable (original_mass_observation_strongly_measurable D hT hK hB hBd)
  have rm : Measurable (fun r : spectrum ℝ R=>(r:ℝ)) := continuous_subtypeVal.measurable
  have fm : StronglyMeasurable f := by
    unfold f compactScalarTest
    exact StronglyMeasurable.ite (measurableSet_lt measurable_const rm)
      (hsm.comp_measurable (rm.inv.sub_const 1)) stronglyMeasurable_const
  refine (integrable_const (‖ell‖*A)).mono' fm.aestronglyMeasurable ?_
  exact ae_of_all _ fun r=>by
    by_cases h : 0<(r:ℝ)
    · simpa only [f,compactScalarTest,ite_eq_left h] using hdom ((r:ℝ)⁻¹-1)
    · have Z : 0≤‖ell‖*A := mul_nonneg (norm_nonneg _) (by unfold A; positivity)
      simpa only [f,compactScalarTest,ite_eq_right h,norm_zero] using Z

/-- Derive the tested integrability, then immediately apply the
spectral Green lemma on the same given compact centre resolvent. -/
theorem original_energy_observed_centre_weak_test
    {T K B Bdiff : ℝ} (D : MassObservationEnergy U T K B Bdiff)
    (hT : 0≤T) (hK : 0≤K) (hB : 0≤B) (hBd : 0≤Bdiff)
    (R : H→L[ℂ]H) (hR : IsSelfAdjoint R) (HR : spectrum ℝ R⊆Icc 0 1)
    (u : H) (box mass : U→L[ℝ]ℝ) (source : ℝ)
    (eq : ∀ m≥0,box (D.response m)-m*mass (D.response m)=source) :
    let boxRead := fun m=>box (D.extendedResponse m)
    let scalarRead := fun m=>mass (D.extendedResponse m)
    let μ := vectorMeasure R hR u
    Integrable (fun r : spectrum ℝ R=>(r:ℝ)*compactScalarTest R boxRead r) μ ∧
      Integrable (fun r : spectrum ℝ R=>(1-(r:ℝ))*compactScalarTest R scalarRead r) μ ∧
      (∫ r,(r:ℝ)*compactScalarTest R boxRead r ∂μ)-
        (∫ r,(1-(r:ℝ))*compactScalarTest R scalarRead r ∂μ)=
      (inner ℂ u (R u)).re*source := by
  intro boxRead scalarRead μ
  let r := fun r : spectrum ℝ R => (r:ℝ)
  have rm : Measurable r := continuous_subtypeVal.measurable
  have hs : ∀ᵐ y ∂μ,r y∈Icc (0:ℝ) 1 := ae_of_all _ (fun r=>HR r.2)
  have A := compact_energy_observer_integrable D hT hK hB hBd R hR HR u box
  have B' := compact_energy_observer_integrable D hT hK hB hBd R hR HR u mass
  have I₁ : Integrable (fun y : spectrum ℝ R=>(y:ℝ)*compactScalarTest R boxRead y) μ := by
    simpa only [r,smul_eq_mul] using
      (compact_mass_unit_interval r rm.aemeasurable hs (compactScalarTest R boxRead) A).1
  have I₂ : Integrable (fun y : spectrum ℝ R=>(1-(y:ℝ))*compactScalarTest R scalarRead y) μ := by
    simpa only [r,smul_eq_mul] using
      (compact_mass_unit_interval r rm.aemeasurable hs (compactScalarTest R scalarRead) B').2
  have E (m : ℝ) (hm : 0≤m) : boxRead m-m*scalarRead m=source := by
    simpa only [boxRead,scalarRead,MassObservationEnergy.extendedResponse,max_eq_left hm] using eq m hm
  exact ⟨I₁,I₂,original_spectral_green_minimal_weak_test R hR HR u boxRead scalarRead source E I₁ I₂⟩

#print axioms compact_energy_observer_integrable
#print axioms original_energy_observed_centre_weak_test
end
end SAQG.Release.Section35

