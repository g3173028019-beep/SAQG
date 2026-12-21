import Release.RecordPositiveMetricInvert
import Release.RecordDensePhysicalGraph
import Release.ClosedMassFormRepresentation
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The real corrected state Hilbert space and the genuine closed
energy graph of the literal three-channel comparison. -/
namespace SAQG.Release.PhysicalMassHilbert
open MeasureTheory Set ContinuousLinearMap
open SAQG.Release.RecordMassGraph SAQG.Release.RecordPositiveMetric
open SAQG.Release.ShiftedMassSelfAdjoint
open scoped ENNReal InnerProductSpace LinearPMap
noncomputable section
set_option maxHeartbeats 1100000

abbrev Incoming (σ : Measure ℝ) := WithLp 2 (H σ × H σ)
abbrev State (ν σ : Measure ℝ) := WithLp 2 (H ν × Incoming σ)
abbrev StatePair (ν σ : Measure ℝ) := WithLp 2 (State ν σ × State ν σ)

def incomingRaw (σ : Measure ℝ) : Incoming σ ≃L[ℂ] H σ × H σ :=
  WithLp.prodContinuousLinearEquiv 2 ℂ (H σ) (H σ)

def outputCoordinates (ν σ : Measure ℝ) : State ν σ ≃L[ℂ] D ν σ :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (H ν) (Incoming σ)).trans
    ((ContinuousLinearEquiv.refl ℂ (H ν)).prodCongr (incomingRaw σ))

def inputCoordinates (ν σ : Measure ℝ) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) : State ν σ ≃L[ℂ] D ν σ :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (H ν) (Incoming σ)).trans
    ((ContinuousLinearEquiv.refl ℂ (H ν)).prodCongr
      ((coordinateEquiv χ v hκ).symm.trans (incomingRaw σ)))

def kineticInner (ν σ : Measure ℝ) (χ : ℝ) (v : Incoming σ)
    (x y : D ν σ) : ℂ :=
  let gx := (incomingRaw σ).symm x.2
  let gy := (incomingRaw σ).symm y.2
  inner ℂ x.1 y.1+inner ℂ gx gy-(χ:ℂ)*star (inner ℂ v gx)*inner ℂ v gy

theorem actual_kinetic_inner (ν σ : Measure ℝ) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) (x y : D ν σ) :
    inner ℂ ((inputCoordinates ν σ χ v hκ).symm x)
      ((inputCoordinates ν σ χ v hκ).symm y) = kineticInner ν σ χ v x y := by
  let gx := (incomingRaw σ).symm x.2
  let gy := (incomingRaw σ).symm y.2
  change inner ℂ x.1 y.1+inner ℂ (coordinate χ v gx) (coordinate χ v gy) =
    inner ℂ x.1 y.1+inner ℂ gx gy-(χ:ℂ)*star (inner ℂ v gx)*inner ℂ v gy
  rw [coordinate_inner χ v gx gy hκ]
  ring

def physicalEnergyGraph (ν σ : Measure ℝ) (z : H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) : Submodule ℂ (StatePair ν σ) :=
  (shiftedEnergySubmodule ν σ z (incomingRaw σ v)).comap
    (((inputCoordinates ν σ χ v hκ).toLinearEquiv.toLinearMap.prodMap
      (outputCoordinates ν σ).toLinearEquiv.toLinearMap).comp
      (WithLp.linearEquiv 2 ℂ (State ν σ × State ν σ)).toLinearMap)

theorem physicalEnergyGraph_closed (ν σ : Measure ℝ) (z : H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) : IsClosed (↑(physicalEnergyGraph ν σ z χ v hκ) : Set (StatePair ν σ)) := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℂ (State ν σ) (State ν σ)).trans
    ((inputCoordinates ν σ χ v hκ).prodCongr (outputCoordinates ν σ))
  exact (shiftedEnergySubmodule_closed ν σ z (incomingRaw σ v)).preimage L.continuous

instance graphComplete (ν σ : Measure ℝ) (z : H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) : CompleteSpace (physicalEnergyGraph ν σ z χ v hκ) :=
  (physicalEnergyGraph_closed ν σ z χ v hκ).isComplete.completeSpace_coe

def graphInput (ν σ : Measure ℝ) (z : H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) :
    (physicalEnergyGraph ν σ z χ v hκ) →L[ℂ] State ν σ :=
  (ContinuousLinearMap.fst ℂ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap.comp
      (physicalEnergyGraph ν σ z χ v hκ).subtypeL)

def graphMass (ν σ : Measure ℝ) (z : H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) :
    (physicalEnergyGraph ν σ z χ v hκ) →L[ℂ] State ν σ :=
  (ContinuousLinearMap.snd ℂ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap.comp
      (physicalEnergyGraph ν σ z χ v hκ).subtypeL)

theorem graphInput_dense (ν σ : Measure ℝ) (z : H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) : DenseRange (graphInput ν σ z χ v hκ) := by
  let I := inputCoordinates ν σ χ v hκ
  let O := outputCoordinates ν σ
  have hd := (shiftedEnergyDomain_dense ν σ z (incomingRaw σ v)).preimage I.toHomeomorph.isOpenMap
  apply hd.mono
  intro x hx
  obtain ⟨y,hy⟩ := hx
  let X : StatePair ν σ := WithLp.toLp 2 (x,O.symm y)
  have hX : X∈physicalEnergyGraph ν σ z χ v hκ := by
    change (I x,O (O.symm y)) ∈ shiftedEnergySubmodule ν σ z (incomingRaw σ v)
    rw [O.apply_symm_apply]
    exact hy
  exact ⟨⟨X,hX⟩,rfl⟩

theorem graphInner_exact (ν σ : Measure ℝ) (z : H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) (d e : physicalEnergyGraph ν σ z χ v hκ) :
    inner ℂ d e =
      inner ℂ (graphInput ν σ z χ v hκ d) (graphInput ν σ z χ v hκ e) +
      inner ℂ (graphMass ν σ z χ v hκ d) (graphMass ν σ z χ v hκ e) := rfl

#print axioms actual_kinetic_inner
#print axioms physicalEnergyGraph_closed
#print axioms graphInput_dense
#print axioms graphInner_exact
end
end SAQG.Release.PhysicalMassHilbert
