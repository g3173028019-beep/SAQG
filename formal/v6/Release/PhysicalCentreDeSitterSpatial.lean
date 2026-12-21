import Release.DeSitterSpatialSpectral
import Release.PhysicalCentreRetardedSubmodule

/-! Actual three-channel graph and its conformal de Sitter retarded
spatial realization. The same Riesz resolvent satisfying the represented
mass graph identity supplies the compact vector measure in the support
statement and in the Bochner integrability bound. -/
namespace SAQG.Release.ShiftedMassSelfAdjoint
open MeasureTheory Set SAQG.Release.MinkowskiSphere SAQG.Release.CentreFibreMeasure
open SAQG.Release.ConformalScalarKG
open scoped FourierTransform Real
noncomputable section
set_option maxHeartbeats 850000

variable {D K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def GraphDeSitterCertificate (J : D→L[ℂ]K) (hJ : DenseRange J) (T : ℝ) : Prop :=
  let R := graphResolvent J
  ∃ hR : IsSelfAdjoint R, ∃ U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ,
    (∀ u w, (u,w)∈(representedMass J hJ).graph ↔ R (u+w)=u) ∧
    Continuous U ∧ (∀ p m, 0≤m → spatialCertificateMode U T p m) ∧
    (∀ f : Space3→ℂ, Integrable (𝓕 f) → ∀ u : K, ∀ t∈Icc (0:ℝ) T, ∀ x : Space3,
      Integrable (fun r => compactGreen R (fun m z => massiveSpatial U m f z.1 z.2) r (t,x))
        (vectorMeasure R hR u)) ∧
    (∀ f : Space3→ℂ, Continuous f → Integrable f → Integrable (𝓕 f) →
      ∀ u : K, ∀ S : Set Space3, IsCompact S → (∀ x∉S, f x=0) →
      tsupport (fun z : {z : ℝ×Space3 // z.1≤T} => centreDeSitterSpatial R hR U f u z.val) ⊆
        {z : {z : ℝ×Space3 // z.1≤T} | z.val∈metricFuture S})

theorem graph_deSitter_spatial (J : D→L[ℂ]K) (hJ : DenseRange J) (hn : ‖J‖≤1)
    (T : ℝ) (hT : 0≤T) (hT₁ : T<1) :
    GraphDeSitterCertificate J hJ T := by
  let R := graphResolvent J
  let hR := (graphResolvent_positive J).isSelfAdjoint
  have hnR : ‖R‖≤1 := by
    have hh := ContinuousLinearMap.norm_adjoint_comp_self J.adjoint
    rw [ContinuousLinearMap.adjoint_adjoint] at hh
    rw [show R = graphResolvent J from rfl,graphResolvent,hh,LinearIsometryEquiv.norm_map]
    exact (mul_le_mul_of_nonneg_right hn (norm_nonneg J)).trans (by simpa only [one_mul] using hn)
  have hs : spectrum ℝ R ⊆ Icc 0 1 := fun r hr =>
    ⟨spectrum_nonneg_of_nonneg (graphResolvent_positive J).nonneg hr,
      (Real.le_norm_self r).trans ((spectrum.norm_le_norm_of_mem hr).trans hnR)⟩
  obtain ⟨U,hU,hmode,hcone⟩ := deSitter_spatial_certificate T hT hT₁
  refine ⟨hR,U,representedMass_resolvent_pair_iff J hJ,hU,hmode,?_,?_⟩
  · intro f hF u t ht x
    exact (centreDeSitterSpatial_integrable T R hR hs U hU hmode f hF u t ht x).1
  · intro f hfc hf hF u S hS hfS
    exact centreDeSitterSpatial_closed_future R hR hs U T hT₁ hcone f hfc hf hF u S hS hfS

#print axioms graph_deSitter_spatial
end
end SAQG.Release.ShiftedMassSelfAdjoint

namespace SAQG.Release.PhysicalMassHilbert
open MeasureTheory Set
open SAQG.Release.ShiftedMassSelfAdjoint SAQG.Release.RecordMassGraph
noncomputable section
set_option maxHeartbeats 800000
attribute [local irreducible] physicalEnergyGraph graphInput graphMass

def SubmoduleDeSitterCertificate {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : Submodule ℂ E) (hG : IsClosed (↑G : Set E))
    (J : G→L[ℂ]K) (hJ : DenseRange J) (T : ℝ) : Prop :=
  let _ : CompleteSpace G := hG.isComplete.completeSpace_coe
  GraphDeSitterCertificate J hJ T

theorem submodule_deSitter_spatial {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : Submodule ℂ E) (hG : IsClosed (↑G : Set E))
    (J : G→L[ℂ]K) (hJ : DenseRange J) (hn : ‖J‖≤1)
    (T : ℝ) (hT : 0≤T) (hT₁ : T<1) :
    SubmoduleDeSitterCertificate G hG J hJ T := by
  let _ : CompleteSpace G := hG.isComplete.completeSpace_coe
  exact graph_deSitter_spatial J hJ hn T hT hT₁

theorem physical_centre_deSitter_spatial
    (ν σ : Measure ℝ) (z : H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) (T : ℝ) (hT : 0≤T) (hT₁ : T<1) :
    SubmoduleDeSitterCertificate (E:=StatePair ν σ) (K:=State ν σ)
      (physicalEnergyGraph ν σ z χ v hκ) (physicalEnergyGraph_closed ν σ z χ v hκ)
      (graphInput ν σ z χ v hκ) (graphInput_dense ν σ z χ v hκ) T :=
  submodule_deSitter_spatial (E:=StatePair ν σ) (K:=State ν σ)
    (physicalEnergyGraph ν σ z χ v hκ) (physicalEnergyGraph_closed ν σ z χ v hκ)
    (graphInput ν σ z χ v hκ) (graphInput_dense ν σ z χ v hκ)
    (graphInput_norm_le_one ν σ z χ v hκ) T hT hT₁

#print axioms physical_centre_deSitter_spatial
end
end SAQG.Release.PhysicalMassHilbert
