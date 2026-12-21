import Release.ActualPhysicalCentreMass
import Release.PhysicalCentreDeSitterSpatial

/-! Same measured mixed-exposure data as rev:massform: no replacement
mass-spectrum law is supplied. The printed strict kinetic margin remains
the only positivity input to the actual three-channel graph construction. -/
namespace SAQG.Release.ActualPhysicalCentreMass
open MeasureTheory Set SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ActualInverseMoments
open SAQG.Release.InverseMoments SAQG.Release.ProfileThreshold
open SAQG.Release.ActualIncomingProfiles SAQG.Release.PhysicalMassHilbert
open SAQG.Release.RecordMassGraph SAQG.Release.RecordShiftVector
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_physical_centre_deSitter (S : SpectralPort ι)
    (M x a b δ η mφ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (N : Measure ℝ) (T : ℝ) (hT : 0≤T) (hT₁ : T<1) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    let τ := 1/moment P 0 0
    let χ := 1+η^2*(τ^2*moment P 1 0-1)
    let ν := ENNReal.ofReal F • N
    let σ := incidentMeasure
    let H := spacelikeH P
    let w₁ := gravWeight F H
    let w₂ := scalarWeight (4*mφ^2) F H
    let B₀ := ∫ s in Ici (0:ℝ), w₁ s+w₂ s
    RetardedPresentation Q M F N →
    0<1-χ*B₀ →
    ∃ (z : Lp ℂ 2 ν) (v : Incoming σ) (hκ : 0<1-χ*‖v‖^2),
      z =ᵐ[ν] shiftProfile η τ ∧
      (fun s => ‖(WithLp.ofLp v).1 s‖^2) =ᵐ[σ] w₁ ∧
      (fun s => ‖(WithLp.ofLp v).2 s‖^2) =ᵐ[σ] w₂ ∧
      IsSelfAdjoint (centreMass ν σ z χ v hκ) ∧
      SubmoduleDeSitterCertificate (E:=StatePair ν σ) (K:=State ν σ)
        (physicalEnergyGraph ν σ z χ v hκ) (physicalEnergyGraph_closed ν σ z χ v hκ)
        (graphInput ν σ z χ v hκ) (graphInput_dense ν σ z χ v hκ) T := by
  intro Q F P τ χ ν σ H w₁ w₂ B₀ hRet hB
  obtain ⟨z,v,hκ,hz,h₁,h₂,hMsa⟩ :=
    actual_physical_centre_mass S M x a b δ η mφ hM hx ha hb hδ hg N hRet hB
  exact ⟨z,v,hκ,hz,h₁,h₂,hMsa,physical_centre_deSitter_spatial ν σ z χ v hκ T hT hT₁⟩

#print axioms actual_physical_centre_deSitter
end
end SAQG.Release.ActualPhysicalCentreMass
