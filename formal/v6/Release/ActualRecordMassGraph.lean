import Release.RecordMassGraph
import Release.RecordShiftVector
import Release.ActualInverseMoments

/-! Closed continuum record mass graph on the same actual prepared measure
as the physical response, with the literal η/(I t) shift. -/
namespace SAQG.Release.ActualRecordMassGraph
open MeasureTheory SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ActualInverseMoments
open SAQG.Release.InverseMoments SAQG.Release.RecordShiftVector SAQG.Release.RecordMassGraph
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 800000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_record_mass_shift_and_closed_graph (S : SpectralPort ι)
    (M x a b δ η : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (N : Measure ℝ) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia Q M
    let τ := 1/(moment (normalizedActualClamped Q) 0 0)
    let ν := ENNReal.ofReal F • N
    let σ := volume.restrict (Set.Ici (0:ℝ))
    RetardedPresentation Q M F N →
    ∃ z : H ν, z =ᵐ[ν] shiftProfile η τ ∧
      ∀ v : H σ × H σ, IsClosed
        ((fun w : (H ν × (H σ × H σ)) × _ =>
          (physicalShift ν σ z v w.1,w.2)) ⁻¹'
          diagonalEnergyGraph ν σ) := by
  intro Q F τ ν σ hRet
  obtain ⟨_,_,hN,_⟩ := inverse_moments_of_every_actual_retarded_presentation
    S M x a b δ hM hx ha hb hd hg N hRet
  obtain ⟨z,hz⟩ := real_record_shift_vector_exists N F η τ hN
  exact ⟨z,hz,shifted_energy_graph_closed ν σ z⟩

#print axioms actual_record_mass_shift_and_closed_graph
end
end SAQG.Release.ActualRecordMassGraph
