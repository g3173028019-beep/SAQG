import Release.CentreCompactGreen
import Release.PhysicalMassHilbert
import Release.PhysicalCentreRetardedSubmodule
import Release.RepresentedMassResolventPair
import Release.CentrePositiveResolvent

/-! Standard scalar Green is a named external input, not a Lean axiom.
For the given source and tests it supplies its ordinary massive weak
equation and retarded support. The distinct uniform mass estimate and
measurability are explicit hypotheses on its output. Their Bochner
assembly is proved on the *actual represented centre spectral measure*.
The reciprocal cutoff r=0 creates no hidden mass moment or atom premise. -/
namespace SAQG.Release.Section35
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap
open SAQG.Release.CentreFibreMeasure SAQG.Release.RetardedDirectIntegral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {X U W : Type*} [TopologicalSpace X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Output interface for one smooth compact source from the external
normally hyperbolic Green theorem, after choosing a legitimate common
response/test space. The wave functional tests the metric □ without a
mass term; the mass test is the zeroth-order pairing. -/
structure ExternalScalarGreenReadout (X U W : Type*) [TopologicalSpace X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] where
  response : ℝ→U
  waveTest : U→L[ℝ]W
  massTest : U→L[ℝ]W
  sourceTest : W
  evaluation : X→U→L[ℝ]ℝ
  closedCausalFuture : Set X
  closedFuture : IsClosed closedCausalFuture
  externalWeakGreen : ∀ m≥0,waveTest (response m)-m • massTest (response m)=sourceTest
  externalRetardedSupport : ∀ m≥0,∀ x∉closedCausalFuture,evaluation x (response m)=0
  spectralMeasurable : StronglyMeasurable response
  cap : ℝ
  cap_nonnegative : 0≤cap
  uniformMassBound : ∀ m≥0,‖response m‖≤cap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def centreReadoutFibre (R : H→L[ℂ]H) (d : ExternalScalarGreenReadout X U W)
    (r : spectrum ℝ R) : U :=
  if 0<(r:ℝ) then d.response ((r:ℝ)⁻¹-1) else 0

def actualCentreReadout (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (d : ExternalScalarGreenReadout X U W) (u : H) : U :=
  ∫ r,centreReadoutFibre R d r ∂vectorMeasure R hR u

def resolventTestedCentreReadout (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (d : ExternalScalarGreenReadout X U W) (u : H) : U :=
  ∫ r,(r:ℝ) • centreReadoutFibre R d r ∂vectorMeasure R hR u

theorem original_actual_vector_measure_green_transfer
    (R : H→L[ℂ]H) (hR : IsSelfAdjoint R) (HR : spectrum ℝ R⊆Icc 0 1)
    (d : ExternalScalarGreenReadout X U W) (u : H) :
    Integrable (centreReadoutFibre R d) (vectorMeasure R hR u) ∧
    ‖actualCentreReadout R hR d u‖≤‖u‖^2*d.cap ∧
    d.waveTest (resolventTestedCentreReadout R hR d u)-
      d.massTest (actualCentreReadout R hR d u-resolventTestedCentreReadout R hR d u)=
      (inner ℂ u (R u)).re • d.sourceTest ∧
    tsupport (fun x=>d.evaluation x (actualCentreReadout R hR d u))⊆d.closedCausalFuture := by
  let μ := vectorMeasure R hR u
  let f := centreReadoutFibre R d
  let r0 : spectrum ℝ R→ℝ := fun r=>r
  have rm : Measurable r0 := continuous_subtypeVal.measurable
  have hspec : ∀ᵐ r ∂μ,r0 r∈Icc (0:ℝ) 1 := ae_of_all _ (fun r=>HR r.2)
  have fm : StronglyMeasurable f := by
    unfold f centreReadoutFibre
    apply StronglyMeasurable.ite
    · exact measurableSet_lt measurable_const rm
    · exact d.spectralMeasurable.comp_measurable (rm.inv.sub_const 1)
    · exact stronglyMeasurable_const
  have B (r : spectrum ℝ R) : ‖f r‖≤d.cap := by
    by_cases T : 0<(r:ℝ)
    · simpa only [f,centreReadoutFibre,ite_eq_left T] using
        d.uniformMassBound _ (compact_coordinate_nonneg R HR r T)
    · simpa [f,centreReadoutFibre,T] using d.cap_nonnegative
  have iF : Integrable f μ := (integrable_const d.cap).mono' fm.aestronglyMeasurable (ae_of_all _ B)
  obtain ⟨iR,iM⟩ := compact_mass_unit_interval r0 rm.aemeasurable hspec f iF
  have core : (∫ r,(1-r0 r) • f r ∂μ)=(∫ r,f r ∂μ)-(∫ r,r0 r • f r ∂μ) := by
    rw [← integral_sub iF iR]
    apply integral_congr_ae
    exact ae_of_all _ (fun r=>by
      change (1-r0 r) • f r=f r-r0 r • f r
      rw [sub_smul,one_smul])
  have summed : d.waveTest (∫ r,r0 r • f r ∂μ)-
      d.massTest (∫ r,(1-r0 r) • f r ∂μ)=(∫ r,r0 r ∂μ) • d.sourceTest := by
    rw [← d.waveTest.integral_comp_comm iR,← d.massTest.integral_comp_comm iM,
      ← integral_sub (d.waveTest.integrable_comp iR) (d.massTest.integrable_comp iM),← integral_smul_const]
    apply integral_congr_ae
    filter_upwards with r
    by_cases T : 0<(r:ℝ)
    · have E : (1-r0 r)=(r0 r)*((r:ℝ)⁻¹-1) := by
        change 1-(r:ℝ)=(r:ℝ)*((r:ℝ)⁻¹-1)
        field_simp [T.ne']
      simp only [map_smul]
      rw [E,← smul_smul,←smul_sub]
      exact congrArg (fun w=>r0 r • w)
        (by simpa only [f,centreReadoutFibre,ite_eq_left T] using
          d.externalWeakGreen _ (compact_coordinate_nonneg R HR r T))
    · have Z : r0 r=0 := le_antisymm (not_lt.mp T) (HR r.2).1
      simp [Z,f,centreReadoutFibre,T]
  refine ⟨iF,?_,?_,?_⟩
  · unfold actualCentreReadout
    calc
      _ ≤ ∫ r,‖f r‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : spectrum ℝ R,d.cap ∂μ :=
        integral_mono_ae iF.norm (integrable_const _) (ae_of_all _ B)
      _ = _ := by simp [μ,vectorMeasure_mass, mul_comm]
  · unfold resolventTestedCentreReadout actualCentreReadout
    rw [← core,← vectorMeasure_resolvent_moment R hR u]
    exact summed
  · apply closure_minimal _ d.closedFuture
    intro x X
    by_contra O
    apply X
    change d.evaluation x (∫ r,f r ∂μ)=0
    rw [← (d.evaluation x).integral_comp_comm iF]
    apply integral_eq_zero_of_ae
    filter_upwards with r
    change d.evaluation x (f r)=0
    by_cases T : 0<(r:ℝ)
    · simpa only [f,centreReadoutFibre,ite_eq_left T] using
        d.externalRetardedSupport _ (compact_coordinate_nonneg R HR r T) x O
    · simp [f,centreReadoutFibre,T]


open SAQG.Release.ShiftedMassSelfAdjoint SAQG.Release.PhysicalMassHilbert
open SAQG.Release.RecordMassGraph
attribute [local irreducible] physicalEnergyGraph graphInput graphMass

def GraphExternalGreenCertificate
    {D K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : D→L[ℂ]K) (hJ : DenseRange J) (d : ExternalScalarGreenReadout X U W) : Prop :=
    let R := graphResolvent J
    ∃ hR : IsSelfAdjoint R,
      (∀ u w, (u,w)∈(representedMass J hJ).graph ↔ R (u+w)=u) ∧
      ∀ u, Integrable (centreReadoutFibre R d) (vectorMeasure R hR u) ∧
      ‖actualCentreReadout R hR d u‖≤‖u‖^2*d.cap ∧
      d.waveTest (resolventTestedCentreReadout R hR d u)-
        d.massTest (actualCentreReadout R hR d u-resolventTestedCentreReadout R hR d u)=
        (inner ℂ u (R u)).re • d.sourceTest ∧
      tsupport (fun x=>d.evaluation x (actualCentreReadout R hR d u))⊆d.closedCausalFuture

theorem external_green_lifts_same_mass_graph
    {D K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J M : D→L[ℂ]K) (hJ : DenseRange J)
    (hG : ∀ a b,inner ℂ a b=inner ℂ (J a) (J b)+inner ℂ (M a) (M b))
    (d : ExternalScalarGreenReadout X U W) : GraphExternalGreenCertificate J hJ d := by
  let R := graphResolvent J
  have hR : IsSelfAdjoint R := (graphResolvent_positive J).isSelfAdjoint
  have Rspec : spectrum ℝ R⊆Icc 0 1 := graphResolvent_real_spectrum J M hG
  exact ⟨hR,representedMass_resolvent_pair_iff J hJ,
    fun u=>original_actual_vector_measure_green_transfer R hR Rspec d u⟩

def SubmoduleExternalGreenCertificate {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : Submodule ℂ E) (hG : IsClosed (↑G : Set E)) (J : G→L[ℂ]K) (hJ : DenseRange J)
    (d : ExternalScalarGreenReadout X U W) : Prop :=
  let _ : CompleteSpace G := hG.isComplete.completeSpace_coe
  GraphExternalGreenCertificate J hJ d

theorem submodule_external_green {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : Submodule ℂ E) (hG : IsClosed (↑G : Set E)) (J M : G→L[ℂ]K) (hJ : DenseRange J)
    (h : ∀ a b,inner ℂ a b=inner ℂ (J a) (J b)+inner ℂ (M a) (M b))
    (d : ExternalScalarGreenReadout X U W) : SubmoduleExternalGreenCertificate G hG J hJ d := by
  let _ : CompleteSpace G := hG.isComplete.completeSpace_coe
  exact external_green_lifts_same_mass_graph J M hJ h d

/-- The external scalar wave theorem is bound to the very same corrected
three-channel physical mass graph, not to the clamped or released
record input measure as a new centre-mass distribution. -/
theorem original_physical_centre_external_scalar_green
    (ν σ : Measure ℝ) (z : SAQG.Release.RecordMassGraph.H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) (d : ExternalScalarGreenReadout X U W) :
    SubmoduleExternalGreenCertificate (E:=StatePair ν σ) (K:=State ν σ)
      (physicalEnergyGraph ν σ z χ v hκ) (physicalEnergyGraph_closed ν σ z χ v hκ)
      (graphInput ν σ z χ v hκ) (graphInput_dense ν σ z χ v hκ) d :=
  submodule_external_green (E:=StatePair ν σ) (K:=State ν σ)
    (physicalEnergyGraph ν σ z χ v hκ) (physicalEnergyGraph_closed ν σ z χ v hκ)
    (graphInput ν σ z χ v hκ) (graphMass ν σ z χ v hκ)
    (graphInput_dense ν σ z χ v hκ) (graphInner_exact ν σ z χ v hκ) d

#print axioms original_actual_vector_measure_green_transfer
#print axioms external_green_lifts_same_mass_graph
#print axioms original_physical_centre_external_scalar_green
end
end SAQG.Release.Section35
