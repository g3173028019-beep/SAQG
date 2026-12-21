import Gravity.Section09PhysicalTemporalCkCurl

/-! The coefficient of the fourth control is evaluated on the unchanged
original lower CK jet, even when originally computed from the perturbed
visiting solution. This is an identity of actual fderiv fields. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.AnalyticCK SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialCKFirstOrder SAQG.Sections.Gravity.MaterialCKActualFirstOrder
open SAQG.Sections.Gravity.MaterialExterior
open Set
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem original_actual_CK_lower_readout_same_on_cut (X Y : TX StageSpace→MovingInput)
    {K : Set StageSpace} (OK : IsOpen K)
    (AX : ∀ x∈K,AnalyticAt ℝ X (0,x)) (AY : ∀ x∈K,AnalyticAt ℝ Y (0,x))
    (L : MaterialSameCutJets K Y X 1) (x : StageSpace) (hx : x∈K) :
    actualTemporalHistoryLower Y (0,x)=actualTemporalHistoryLower X (0,x) := by
  let ux := physExt temporalStages X
  let uy := physExt temporalStages Y
  have uxA (x : StageSpace) (hx : x∈K) : AnalyticAt ℝ ux (0,x) :=
    physical_enlarged_analytic temporalStages (AX x hx)
  have uyA (x : StageSpace) (hx : x∈K) : AnalyticAt ℝ uy (0,x) :=
    physical_enlarged_analytic temporalStages (AY x hx)
  have E : EqOn (fun x=>uy (0,x)) (fun x=>ux (0,x)) K := by
    intro y hy
    refine Prod.ext (L 0 (by decide) y hy) (Prod.ext ?_ ?_)
    · exact L.temporal (r:=0) AY AX 0 le_rfl y hy
    · funext i
      exact L.spatial OK (temporalStages i) AY AX 0 (by decide) y hy
  have Q : MaterialSameCutJets K uy ux 0 := by
    intro k hk y hy
    rw [Nat.le_zero.mp hk]
    exact E hy
  have P : spaceDeriv uy (0,x)=spaceDeriv ux (0,x) := by
    apply ContinuousLinearMap.ext
    intro v
    exact Q.spatial OK v uyA uxA 0 le_rfl x hx
  have K : state uy (0,x)=state ux (0,x) := Prod.ext rfl (Prod.ext (E hx) P)
  exact congrArg actualTemporalStateLower K

#print axioms original_actual_CK_lower_readout_same_on_cut
end
end SAQG.Sections.Gravity.MaterialGramConnection
