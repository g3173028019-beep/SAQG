import CK.ActualRegisteredCauchySplice
import CK.TemporalQuietLaunchSeed
import CK.TemporalMeasuredLaunch
import Gravity.MaterialCKSpatialAnalytic
/-! The nonlinear temporal launch is measured on the actual incoming
x-history. Only the position and true first/twice-spatial jets enter
the fixed launch equations; the trial velocity enters the time norm. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024

def actualIncomingTemporalLaunchJet (prior : JointLift→MovingInput) (d : Fin 3→JointTransverse)
    (x : JointTransverse) : LowerCKJet :=
  let X:=actualIncomingPosition tOriginalOrder prior
  let V:=fun i=>fun z=>fderiv ℝ X z (d i)
  ⟨X x,0,fun i=>V i x,fun i j=>fderiv ℝ (V j) x (d i),fun _=>0⟩

theorem actual_transferred_temporal_launch_jet_analytic (prior : JointLift→MovingInput)
    (d : Fin 3→JointTransverse) (x : JointTransverse)
    (H : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder x)) :
    AnalyticCKJetAt (actualIncomingTemporalLaunchJet prior d) x := by
  have X:=actual_incoming_joint_position_is_analytic tOriginalOrder prior x H
  have V (i : Fin 3) : AnalyticAt ℝ
      (fun z=>fderiv ℝ (actualIncomingPosition tOriginalOrder prior) z (d i)) x :=
    ((ContinuousLinearMap.apply ℝ MovingInput (d i)).analyticAt _).comp X.fderiv
  exact ⟨X,analyticAt_const,V,fun i j=>((ContinuousLinearMap.apply ℝ MovingInput (d i)).analyticAt _).comp (V j).fderiv,
    fun _=>analyticAt_const⟩

theorem original_temporal_launch_is_literal_trial_velocity_rows
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (v : FieldOffsets) :
    literalTemporalLaunchRows p j N v=analyticCKMatrix p (launchRowsAtVelocity p j v) N *ᵥ v := by
  rw [←actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec]
  funext i
  by_cases h : i=0
  · subst i;rw [launchCKMap_first_row]
    rfl
  · rw [launchCKMap_other_rows p j N v v i h]
    exact Function.update_of_ne h _ _

theorem original_actual_transferred_temporal_launch_jointly_analytic
    (p : ChartParameters) (prior : JointLift→MovingInput) (d : Fin 3→JointTransverse)
    (N : JointTransverse→Tangent) (x : JointTransverse) (v : FieldOffsets)
    (H : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder x))
    (NA : AnalyticTangent N x)
    (FA : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (actualIncomingPosition tOriginalOrder prior x))
    (MA : let j:=actualIncomingTemporalLaunchJet prior d x
      AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2)) :
    AnalyticAt ℝ (fun z : JointTransverse×FieldOffsets=>
      literalTemporalLaunchRows p (actualIncomingTemporalLaunchJet prior d z.1) (N z.1) z.2) (x,v) := by
  let J:=actualIncomingTemporalLaunchJet prior d
  let K:=fun z : JointTransverse×FieldOffsets=>launchRowsAtVelocity p (J z.1) z.2
  have T:=actual_transferred_temporal_launch_jet_analytic prior d x H
  have KV : AnalyticAt ℝ (fun z : JointTransverse×FieldOffsets=>offsetDirection z.2) (x,v) :=
    (analyticAt_const : AnalyticAt ℝ (fun _ : JointTransverse×FieldOffsets=>(0:Spacetime)) (x,v)).prod analyticAt_snd
  have AF : AnalyticAt ℝ (fun z : JointTransverse×FieldOffsets=>z.1) (x,v) := analyticAt_fst
  have KA : AnalyticCKJetAt K (x,v) := by
    refine ⟨?_,KV,?_,?_,?_⟩
    · exact AnalyticAt.comp (f:=Prod.fst) (g:=fun q=>(J q).point) T.point AF
    · intro i
      exact AnalyticAt.comp (f:=Prod.fst) (g:=fun q=>(J q).spatialRate i) (T.space i) AF
    · intro i j
      exact AnalyticAt.comp (f:=Prod.fst) (g:=fun q=>(J q).spatialSecond i j) (T.space2 i j) AF
    · intro i
      exact AnalyticAt.comp (f:=Prod.fst) (g:=fun q=>(J q).mixedSecond i) (T.mixed i) AF
  have NX : AnalyticTangent (fun z : JointTransverse×FieldOffsets=>N z.1) (x,v) :=
    ⟨fun i=>AnalyticAt.comp (f:=Prod.fst) (g:=fun q=>(N q).1 i) (NA.1 i) AF,
      AnalyticAt.comp (f:=Prod.fst) (g:=fun q=>(N q).2) NA.2 AF⟩
  have A := original_CK_actual_common_rows_joint_analytic p KA NX FA MA
  have E : (fun z : JointTransverse×FieldOffsets=>literalTemporalLaunchRows p (J z.1) (N z.1) z.2)=
      fun z=>analyticCKMatrix p (K z) (N z.1) *ᵥ z.2 :=
    funext fun z=>original_temporal_launch_is_literal_trial_velocity_rows p (J z.1) (N z.1) z.2
  rw [E]
  apply AnalyticAt.pi
  intro i
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.analyticAt_fun_sum Finset.univ fun k _=>(A i k).mul
    (((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13=>ℝ) k).analyticAt _).comp analyticAt_snd)

#print axioms actual_transferred_temporal_launch_jet_analytic
#print axioms original_temporal_launch_is_literal_trial_velocity_rows
#print axioms original_actual_transferred_temporal_launch_jointly_analytic
end
end SAQG.Sections.Gravity.MaterialExterior
