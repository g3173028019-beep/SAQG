import CK.TemporalLaunchPrescribedAnalytic
import CK.TransferredQuietTemporalRank
import CK.JointLaunchCircle
/-! Use the exact transferred x jet in the registered simultaneous
Cauchy launch. The package retains the true source seam conditions
and the freely chosen completed scalar, not a presumed velocity. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap Metric
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024
attribute [local irreducible] literalTemporalLaunchRows analyticCKMatrix

abbrev TemporalLaunchLateral := (ℝ×ℝ)×PreparationParameters

def temporalLaunchCoordinates : (TemporalLaunchLateral×ℝ) ≃L[ℝ] JointTransverse :=
  (show (TemporalLaunchLateral×ℝ) ≃ₗ[ℝ] JointTransverse from
    { toFun := fun q=>((q.1.1.1,q.1.1.2,q.2),q.1.2)
      invFun := fun q=>(((q.1.1,q.1.2.1),q.2),q.1.2.2)
      left_inv := by intro q;rfl
      right_inv := by intro q;rfl
      map_add' := by intro q w;rfl
      map_smul' := by intro t q;rfl }).toContinuousLinearEquiv

private theorem launch_coordinates_center (y : ℝ) :
    temporalLaunchCoordinates ((0:TemporalLaunchLateral),y)=quietTemporalCenter y := rfl

theorem original_actual_temporal_uniform_registered_recalibration
    (p : ChartParameters) (prior : JointLift→MovingInput)
    (N : JointTransverse→Tangent) (n : ℕ) (hn : n≠0) (α : ℝ)
    (completion : JointTransverse→ℝ) (seed : ℝ→FieldOffsets)
    (S : Continuous seed)
    (A : ∀ y,let q:=quietTemporalCenter y
      let j:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs q
      AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder q) ∧
      AnalyticTangent N q ∧ AnalyticAt ℝ completion q ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point ∧
      AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2) ∧
      literalTemporalLaunchRows p j (N q) (seed y)=actualTemporalLaunchPrescribed n α completion q ∧
      (analyticCKMatrix p (launchRowsAtVelocity p j (seed y)) (N q)).det≠0)
    (D : ∀ (q : TemporalLaunchLateral×ℝ) (v : FieldOffsets),
      let T:=temporalLaunchCoordinates
      let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs
      literalTemporalLaunchRows p (J (T (ParameterCircle.deck q))) (N (T (ParameterCircle.deck q)))
        (originalRegisteredOffsetTwist v)=literalTemporalLaunchRows p (J (T q)) (N (T q)) v)
    (R : ∀ q : TemporalLaunchLateral×ℝ, actualTemporalLaunchPrescribed n α completion
      (temporalLaunchCoordinates (ParameterCircle.deck q))=
        actualTemporalLaunchPrescribed n α completion (temporalLaunchCoordinates q))
    (Sd : ∀ y,seed (y+2*Real.pi)=originalRegisteredOffsetTwist (seed y)) :
    ∃ ρ > (0:ℝ), ∃ V : (TemporalLaunchLateral×ℝ)→FieldOffsets,
      ∀ q∈ball (0:TemporalLaunchLateral) ρ×ˢ (univ:Set ℝ),
        AnalyticAt ℝ V q ∧
        literalTemporalLaunchRows p (actualIncomingTemporalLaunchJet prior measuredTemporalDirs (temporalLaunchCoordinates q))
          (N (temporalLaunchCoordinates q)) (V q)=actualTemporalLaunchPrescribed n α completion (temporalLaunchCoordinates q) ∧
        (q.1=0→V q=seed q.2) ∧ V (ParameterCircle.deck q)=originalRegisteredOffsetTwist (V q) := by
  let T:=temporalLaunchCoordinates
  let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs
  let f:=fun z : JointTransverse×FieldOffsets=>literalTemporalLaunchRows p (J z.1) (N z.1) z.2
  let F:=fun z : (TemporalLaunchLateral×ℝ)×FieldOffsets=>f (T z.1,z.2)
  let r:=fun q=>actualTemporalLaunchPrescribed n α completion (T q)
  have regular (y : ℝ) : ParameterCircle.jointLaunchRegular F r seed y := by
    let x := ((0:TemporalLaunchLateral),y)
    let q:=quietTemporalCenter y
    obtain ⟨P,N0,C,G,M,B,K⟩:=A y
    have E : T x=q:=launch_coordinates_center y
    have X : AnalyticAt ℝ f (q,seed y) := original_actual_transferred_temporal_launch_jointly_analytic p prior
      measuredTemporalDirs N q (seed y) P N0 G M
    have PAR : AnalyticAt ℝ (fun z : (TemporalLaunchLateral×ℝ)×FieldOffsets=>(T z.1,z.2)) (x,seed y) :=
      (AnalyticAt.comp (f:=fun z : (TemporalLaunchLateral×ℝ)×FieldOffsets=>z.1) (g:=T)
        (T.analyticAt x) analyticAt_fst).prod analyticAt_snd
    have FA : AnalyticAt ℝ F (x,seed y) :=
      AnalyticAt.comp (f:=fun z : (TemporalLaunchLateral×ℝ)×FieldOffsets=>(T z.1,z.2)) (g:=f) ((E.symm ▸ X)) PAR
    have RA : AnalyticAt ℝ r x :=
      AnalyticAt.comp (f:=T) (g:=actualTemporalLaunchPrescribed n α completion)
        (E.symm ▸ source_temporal_launch_prescribed_joint_analytic n hn α completion q C) (T.analyticAt x)
    have B' : F (x,seed y)=r x := by
      change literalTemporalLaunchRows p (J (T x)) (N (T x)) (seed y)=actualTemporalLaunchPrescribed n α completion (T x)
      rw [E];exact B
    obtain ⟨V,VH⟩:=original_temporal_launch_differential_is_a_continuous_equivalence p (J q) (N q) (seed y) K
    let U : FieldOffsets→L[ℝ] ((TemporalLaunchLateral×ℝ)×FieldOffsets):=ContinuousLinearMap.inr ℝ _ _
    have D0 : HasFDerivAt (fun v : FieldOffsets=>(x,v)) U (seed y) := by
      simpa [U] using (U.hasFDerivAt (x:=seed y)).const_add (x,0)
    have D1 : (fderiv ℝ F (x,seed y)).comp U=V.toContinuousLinearMap := by
      have H := (FA.differentiableAt.hasFDerivAt.comp (seed y) D0).fderiv
      have S : (F ∘ fun v : FieldOffsets=>(x,v))=literalTemporalLaunchRows p (J q) (N q) := by
        funext v
        change literalTemporalLaunchRows p (J (T x)) (N (T x)) v=_
        rw [E]
      rw [S,VH.fderiv] at H
      exact H.symm
    exact ⟨FA,RA,B',V,D1⟩
  obtain ⟨ρ,V,Rρ,HV⟩:=ParameterCircle.actual_joint_launch_full_circle F r seed S regular
    originalRegisteredOffsetTwist original_registered_offset_twist_involutive D R Sd
  exact ⟨ρ,Rρ,V,fun q h=>⟨(HV q h).1,(HV q h).2.1.1,(HV q h).2.1.2,(HV q h).2.2⟩⟩

#print axioms original_actual_temporal_uniform_registered_recalibration
end
end SAQG.Sections.Gravity.MaterialExterior
