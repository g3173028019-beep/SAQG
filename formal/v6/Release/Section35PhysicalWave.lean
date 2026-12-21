import Release.PhysicalMassHilbert
import Release.RepresentedCentreWave

/-! rev:massform, lines 9209–9214. The mass in the fixed-momentum strong
wave equation is exactly the represented corrected physical mass graph,
not a second model matched by eigenvalues. -/
namespace SAQG.Release.PhysicalMassHilbert
open Filter Set MeasureTheory
open SAQG.Release.ShiftedMassSelfAdjoint SAQG.Release.RecordMassGraph
open SAQG.Release.CentreUnitaryCutoff
open scoped Topology InnerProductSpace LinearPMap
noncomputable section
set_option maxHeartbeats 1400000
attribute [local irreducible] physicalEnergyGraph graphInput graphMass

def PhysicalUnitaryCertificate
    {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : Submodule ℂ E) (hG : IsClosed (↑G : Set E))
    (J : G→L[ℂ]K) (hJ : DenseRange J) (p : ℝ) : Prop :=
  let _ : CompleteSpace G := hG.isComplete.completeSpace_coe
  let R := graphResolvent J
  ∃ V : ℝ→K ≃ₗᵢ[ℂ] K,
    (∀ t x, Tendsto (fun n => cutoffEvolution R p (cutoffMesh n) t x) atTop (𝓝 (V t x))) ∧
    (∀ x, V 0 x=x) ∧ (∀ t s x, V (t+s) x=V t (V s x)) ∧
    (∀ x, Continuous (fun t => V t x)) ∧
    ∀ x t, ∃ y : K, (R (R x),y)∈(representedMass J hJ).graph ∧
      HasDerivAt (fun u => deriv (fun s => V s (R (R x))) u)
        (-(V t (((p:ℂ)^2) • R (R x) + y))) t

theorem submodule_positive_frequency_wave
    {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : Submodule ℂ E) (hG : IsClosed (↑G : Set E))
    (J L : G→L[ℂ]K) (hJ : DenseRange J)
    (he : ∀ d d', inner ℂ d d' = inner ℂ (J d) (J d') + inner ℂ (L d) (L d'))
    (p : ℝ) : PhysicalUnitaryCertificate G hG J hJ p := by
  let _ : CompleteSpace G := hG.isComplete.completeSpace_coe
  exact represented_mass_positive_frequency_wave_core J L hJ he p

theorem actual_physical_mass_strong_fixed_momentum_wave
    (ν σ : Measure ℝ) (z : H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) (p : ℝ) :
    PhysicalUnitaryCertificate (E:=StatePair ν σ) (K:=State ν σ)
      (physicalEnergyGraph ν σ z χ v hκ)
      (physicalEnergyGraph_closed ν σ z χ v hκ)
      (graphInput ν σ z χ v hκ) (graphInput_dense ν σ z χ v hκ) p :=
  submodule_positive_frequency_wave (E:=StatePair ν σ) (K:=State ν σ)
    (physicalEnergyGraph ν σ z χ v hκ) (physicalEnergyGraph_closed ν σ z χ v hκ)
    (graphInput ν σ z χ v hκ) (graphMass ν σ z χ v hκ)
    (graphInput_dense ν σ z χ v hκ) (graphInner_exact ν σ z χ v hκ) p

#print axioms actual_physical_mass_strong_fixed_momentum_wave
end
end SAQG.Release.PhysicalMassHilbert
