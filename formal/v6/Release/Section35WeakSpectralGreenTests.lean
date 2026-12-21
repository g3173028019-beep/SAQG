import Release.Section35ExternalScalarGreenLift

/-! Weak source-equivalent spectral transfer. No common response norm,
mass-uniform cap, or unweighted mass moment is required: only integrability
of the particular resolvent-weighted scalar observations actually used
in the equation. Support transfers without such a uniform estimate. -/
namespace SAQG.Release.Section35
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap
open SAQG.Release.CentreFibreMeasure SAQG.Release.ShiftedMassSelfAdjoint
open SAQG.Release.PhysicalMassHilbert SAQG.Release.RecordMassGraph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def compactScalarTest (R : H→L[ℂ]H) (f : ℝ→ℝ) (r : spectrum ℝ R) : ℝ :=
  if 0 < (r:ℝ) then f ((r:ℝ)⁻¹-1) else 0

theorem original_spectral_green_minimal_weak_test
    (R : H→L[ℂ]H) (hR : IsSelfAdjoint R) (HR : spectrum ℝ R⊆Icc 0 1)
    (u : H) (boxTest valueTest : ℝ→ℝ) (sourceTest : ℝ)
    (fibre : ∀ m≥0,boxTest m-m*valueTest m=sourceTest)
    (IA : Integrable (fun r : spectrum ℝ R=>(r:ℝ)*compactScalarTest R boxTest r) (vectorMeasure R hR u))
    (IB : Integrable (fun r : spectrum ℝ R=>(1-(r:ℝ))*compactScalarTest R valueTest r) (vectorMeasure R hR u)) :
    (∫ r,(r:ℝ)*compactScalarTest R boxTest r ∂vectorMeasure R hR u)-
      (∫ r,(1-(r:ℝ))*compactScalarTest R valueTest r ∂vectorMeasure R hR u)=
      (inner ℂ u (R u)).re*sourceTest := by
  rw [← vectorMeasure_resolvent_moment R hR u,← integral_mul_const,← integral_sub IA IB]
  apply integral_congr_ae
  filter_upwards with r
  change (r:ℝ)*compactScalarTest R boxTest r-
    (1-(r:ℝ))*compactScalarTest R valueTest r=(r:ℝ)*sourceTest
  by_cases P : 0<(r:ℝ)
  · simp only [compactScalarTest,ite_eq_left P]
    have E : 1-(r:ℝ)=(r:ℝ)*((r:ℝ)⁻¹-1) := by field_simp [P.ne']
    rw [E,mul_assoc,← mul_sub,fibre _ (compact_coordinate_nonneg R HR r P)]
  · have Z : (r:ℝ)=0 := le_antisymm (not_lt.mp P) (HR r.2).1
    simp [compactScalarTest,Z]

variable {X : Type*} [TopologicalSpace X]

/-- A scalar observed response on the same corrected centre spectrum.
Each test is a real scalar Green matrix element; no one mass-uniform
Banach observation is part of this certificate. -/
structure WeakScalarGreenTests (X : Type*) [TopologicalSpace X] where
  boxTest : ℝ→ℝ
  valueTest : ℝ→ℝ
  sourceTest : ℝ
  observation : ℝ→X→ℝ
  future : Set X
  closedFuture : IsClosed future
  externalEquation : ∀ m≥0,boxTest m-m*valueTest m=sourceTest
  externalCone : ∀ m≥0,∀ x∉future,observation m x=0

def GraphWeakExternalGreenCertificate
    {D K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : D→L[ℂ]K) (hJ : DenseRange J) (d : WeakScalarGreenTests X) : Prop :=
  let R := graphResolvent J
  ∃ hR : IsSelfAdjoint R,
    (∀ u w, (u,w)∈(representedMass J hJ).graph ↔ R (u+w)=u) ∧
    ∀ u,
      tsupport (geometricVectorGreen R hR d.observation u) ⊆ d.future ∧
      (Integrable (fun r : spectrum ℝ R=>(r:ℝ)*compactScalarTest R d.boxTest r) (vectorMeasure R hR u) →
      Integrable (fun r : spectrum ℝ R=>(1-(r:ℝ))*compactScalarTest R d.valueTest r) (vectorMeasure R hR u) →
      (∫ r,(r:ℝ)*compactScalarTest R d.boxTest r ∂vectorMeasure R hR u)-
        (∫ r,(1-(r:ℝ))*compactScalarTest R d.valueTest r ∂vectorMeasure R hR u)=
        (inner ℂ u (R u)).re*d.sourceTest)

theorem weak_external_green_same_mass_graph
    {D K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J M : D→L[ℂ]K) (hJ : DenseRange J)
    (hG : ∀ a b,inner ℂ a b=inner ℂ (J a) (J b)+inner ℂ (M a) (M b))
    (d : WeakScalarGreenTests X) : GraphWeakExternalGreenCertificate J hJ d := by
  let R := graphResolvent J
  have hR : IsSelfAdjoint R := (graphResolvent_positive J).isSelfAdjoint
  have Rspec : spectrum ℝ R⊆Icc 0 1 := graphResolvent_real_spectrum J M hG
  refine ⟨hR,representedMass_resolvent_pair_iff J hJ,?_⟩
  intro u
  exact ⟨geometricVectorGreen_closed_future R hR Rspec d.observation _ d.closedFuture d.externalCone u,
    original_spectral_green_minimal_weak_test R hR Rspec u d.boxTest d.valueTest d.sourceTest
      d.externalEquation⟩

def SubmoduleWeakExternalGreenCertificate {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : Submodule ℂ E) (hG : IsClosed (↑G : Set E)) (J : G→L[ℂ]K) (hJ : DenseRange J)
    (d : WeakScalarGreenTests X) : Prop :=
  let _ : CompleteSpace G := hG.isComplete.completeSpace_coe
  GraphWeakExternalGreenCertificate J hJ d

theorem submodule_weak_external_green {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : Submodule ℂ E) (hG : IsClosed (↑G : Set E)) (J M : G→L[ℂ]K) (hJ : DenseRange J)
    (h : ∀ a b,inner ℂ a b=inner ℂ (J a) (J b)+inner ℂ (M a) (M b))
    (d : WeakScalarGreenTests X) : SubmoduleWeakExternalGreenCertificate G hG J hJ d := by
  let _ : CompleteSpace G := hG.isComplete.completeSpace_coe
  exact weak_external_green_same_mass_graph J M hJ h d

attribute [local irreducible] physicalEnergyGraph graphInput graphMass

theorem original_physical_centre_weak_spectral_green
    (ν σ : Measure ℝ) (z : SAQG.Release.RecordMassGraph.H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) (d : WeakScalarGreenTests X) :
    SubmoduleWeakExternalGreenCertificate (E:=StatePair ν σ) (K:=State ν σ)
      (physicalEnergyGraph ν σ z χ v hκ) (physicalEnergyGraph_closed ν σ z χ v hκ)
      (graphInput ν σ z χ v hκ) (graphInput_dense ν σ z χ v hκ) d :=
  submodule_weak_external_green (E:=StatePair ν σ) (K:=State ν σ)
    (physicalEnergyGraph ν σ z χ v hκ) (physicalEnergyGraph_closed ν σ z χ v hκ)
    (graphInput ν σ z χ v hκ) (graphMass ν σ z χ v hκ)
    (graphInput_dense ν σ z χ v hκ) (graphInner_exact ν σ z χ v hκ) d

#print axioms original_spectral_green_minimal_weak_test
#print axioms original_physical_centre_weak_spectral_green
end
end SAQG.Release.Section35
