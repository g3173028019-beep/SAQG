import Release.RetardedGraphCore
import Release.CentreContractiveInjection

/-! The exact physical first graph projection, through the closed
submodule API so that the graph's completeness is not opaque typeclass
search through the literal operator coordinates. -/
namespace SAQG.Release.PhysicalMassHilbert
open MeasureTheory Set ContinuousLinearMap
open SAQG.Release.ShiftedMassSelfAdjoint SAQG.Release.RecordMassGraph
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
attribute [local irreducible] physicalEnergyGraph graphInput graphMass

def SubmoduleRetardedCertificate
    {E K X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace X]
    (G : Submodule ℂ E) (hG : IsClosed (↑G : Set E))
    (J : G→L[ℂ]K) (hJ : DenseRange J) : Prop :=
  let _ : CompleteSpace G := hG.isComplete.completeSpace_coe
  RetardedGraphCertificate (X:=X) J hJ

theorem submodule_retarded
    {E K X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace X]
    (G : Submodule ℂ E) (hG : IsClosed (↑G : Set E))
    (J : G→L[ℂ]K) (hJ : DenseRange J) (hn : ‖J‖≤1) :
    SubmoduleRetardedCertificate (X:=X) G hG J hJ := by
  let _ : CompleteSpace G := hG.isComplete.completeSpace_coe
  exact retarded_from_contractive_graph (X:=X) J hJ hn

theorem physical_centre_retarded_green
    (ν σ : Measure ℝ) (z : H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) {X : Type*} [TopologicalSpace X] :
    SubmoduleRetardedCertificate (E:=StatePair ν σ) (K:=State ν σ) (X:=X)
      (physicalEnergyGraph ν σ z χ v hκ) (physicalEnergyGraph_closed ν σ z χ v hκ)
      (graphInput ν σ z χ v hκ) (graphInput_dense ν σ z χ v hκ) :=
  submodule_retarded (E:=StatePair ν σ) (K:=State ν σ) (X:=X)
    (physicalEnergyGraph ν σ z χ v hκ) (physicalEnergyGraph_closed ν σ z χ v hκ)
    (graphInput ν σ z χ v hκ) (graphInput_dense ν σ z χ v hκ)
    (graphInput_norm_le_one ν σ z χ v hκ)

#print axioms physical_centre_retarded_green
end
end SAQG.Release.PhysicalMassHilbert
