import Release.PhysicalMassHilbertGraph

/-! Riesz applied to the actual corrected kinetic Hilbert graph of the
record and two incident channels. -/
namespace SAQG.Release.PhysicalMassHilbert
open MeasureTheory Set ContinuousLinearMap
open SAQG.Release.RecordMassGraph SAQG.Release.RecordPositiveMetric
open SAQG.Release.ShiftedMassSelfAdjoint
open scoped ENNReal InnerProductSpace LinearPMap
noncomputable section
set_option maxHeartbeats 2600000
attribute [local irreducible] physicalEnergyGraph graphInput graphMass

def centreMass (ν σ : Measure ℝ) (z : H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) : State ν σ →ₗ.[ℂ] State ν σ :=
  representedMass (D:=physicalEnergyGraph ν σ z χ v hκ) (H:=State ν σ) (graphInput ν σ z χ v hκ) (graphInput_dense ν σ z χ v hκ)

theorem centreMass_selfAdjoint (ν σ : Measure ℝ) (z : H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) : IsSelfAdjoint (centreMass ν σ z χ v hκ) :=
  representedMass_selfAdjoint (D:=physicalEnergyGraph ν σ z χ v hκ) (H:=State ν σ) _ _

#print axioms centreMass_selfAdjoint
end
end SAQG.Release.PhysicalMassHilbert
