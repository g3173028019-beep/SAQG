import Gravity.MaterialCKQuietZLaunchCompact
import CK.TransferredQuietTemporalJet
import CK.ActualSequentialFieldTrace
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1500000
set_option autoImplicit false

def nativeZPoint (k : PreparationParameters) (y : ℝ) : TX JointTransverse :=
  (0,angularCenter zOriginalOrder y,k)
def nativeZY : TX JointTransverse := stageSpatialDir (measuredTemporalDirs 2)
def quietRingValue (y : ℝ) : MovingInput := ((0,0,0,y),0)
def quietRingY : MovingInput := ((0,0,0,1),0)
theorem nativeZPoint_deriv (k : PreparationParameters) (y : ℝ) :
    HasDerivAt (nativeZPoint k) nativeZY y := by
  change HasDerivAt (fun v : ℝ => ((0:ℝ),(0,0,v),k)) ((0:ℝ),(0,0,1),(0:PreparationParameters)) y
  exact (hasDerivAt_const _ _).prodMk (((hasDerivAt_const _ _).prodMk
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' y))).prodMk (hasDerivAt_const _ _))
theorem quietRingValue_deriv (y : ℝ) : HasDerivAt quietRingValue quietRingY y := by
  exact ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' y)))).prodMk (hasDerivAt_const _ _)

theorem actual_angular_readback_from_trace
    (Z : TX JointTransverse → MovingInput) (k : PreparationParameters) (y : ℝ)
    (A : AnalyticAt ℝ Z (nativeZPoint k y))
    (T : (Z ∘ nativeZPoint k) =ᶠ[𝓝 y] quietRingValue) :
    Z (nativeZPoint k y)=quietRingValue y ∧
    readPartial Z nativeZY (nativeZPoint k y)=quietRingY ∧
    readPartial (readPartial Z nativeZY) nativeZY (nativeZPoint k y)=0 := by
  have J : (readPartial Z nativeZY ∘ nativeZPoint k) =ᶠ[𝓝 y] fun _ => quietRingY := by
    filter_upwards [((nativeZPoint_deriv k y).continuousAt.tendsto.eventually A.eventually_analyticAt),
      T.eventuallyEq_nhds] with a ha he
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt a (nativeZPoint_deriv k a)).unique
      ((quietRingValue_deriv a).congr_of_eventuallyEq he)
  have D : AnalyticAt ℝ (readPartial Z nativeZY) (nativeZPoint k y) :=
    ((ContinuousLinearMap.apply ℝ MovingInput nativeZY).analyticAt _).comp A.fderiv
  exact ⟨T.eq_of_nhds,J.eq_of_nhds,
    (D.differentiableAt.hasFDerivAt.comp_hasDerivAt y (nativeZPoint_deriv k y)).unique
      ((hasDerivAt_const y quietRingY).congr_of_eventuallyEq J)⟩
#print axioms actual_angular_readback_from_trace
end
end SAQG.Sections.Gravity.MaterialExterior
