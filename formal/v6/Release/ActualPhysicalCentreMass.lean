import Release.PhysicalMassHilbert
import Release.ActualIncomingPair
import Release.ActualRecordMassGraph

/-! Self-adjoint centre mass of rev:massform on the same retarded release
measure, and the two literal measured input profile weights. The printed
strict kinetic margin is retained. -/
namespace SAQG.Release.ActualPhysicalCentreMass
open MeasureTheory Set SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ActualInverseMoments
open SAQG.Release.InverseMoments SAQG.Release.ProfileThreshold
open SAQG.Release.ActualIncomingProfiles SAQG.Release.PhysicalMassHilbert
open SAQG.Release.RecordShiftVector
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_physical_centre_mass (S : SpectralPort ι)
    (M x a b δ η mφ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (N : Measure ℝ) :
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
      IsSelfAdjoint (centreMass ν σ z χ v hκ) := by
  intro Q F P τ χ ν σ H w₁ w₂ B₀ hRet hB
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ
    hM hx ha hb hδ hg).1
  have hQ : Q.mu univ≠0 := by
    intro h0
    unfold F MixedInverse.physicalInertia at hF
    simp [Measure.real_def,h0] at hF
  haveI : IsProbabilityMeasure P := normalized_actual_clamped_probability Q hQ
  have hP : ∀ᵐ t ∂P, Q.minGap≤t := Measure.ae_smul_measure Q.gap _
  have hH : Measurable H := (actual_spacelikeH_continuous P Q.minGap Q.gap_pos hP).measurable
  have hHi : IntegrableOn (fun s => H s^2) (Ici 0) :=
    actual_profile_sq_integrable S M x a b δ hM hx ha hb hδ hg
  have hN := (inverse_moments_of_every_actual_retarded_presentation S M x a b δ
    hM hx ha hb hδ hg N hRet).2.2.1
  obtain ⟨z,hz⟩ := real_record_shift_vector_exists N F η τ hN
  obtain ⟨v,h₁,h₂,hnorm⟩ := actual_two_incident_profiles F (4*mφ^2) H hF
    (by positivity) hH hHi
  have hκ : 0<1-χ*‖v‖^2 := by rw [hnorm]; exact hB
  exact ⟨z,v,hκ,hz,h₁,h₂,centreMass_selfAdjoint ν σ z χ v hκ⟩

#print axioms actual_physical_centre_mass
end
end SAQG.Release.ActualPhysicalCentreMass
