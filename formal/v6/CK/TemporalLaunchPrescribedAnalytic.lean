import CK.ActualTransferredLaunchFit
/-! Literal scalar temporal launch values at the continued incoming
x-slice are analytic jointly in the actual passive preparation
amplitudes; P and Q are the same prescribed angular flux. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024

def actualTemporalLaunchPrescribed (n : ℕ) (α : ℝ) (completion : JointTransverse→ℝ)
    (x : JointTransverse) : FieldOffsets :=
  originalTemporalLaunchTarget n x.2.2.1 α x.1.1 x.1.2.2 (completion x)

theorem source_temporal_launch_prescribed_joint_analytic
    (n : ℕ) (hn : n≠0) (α : ℝ) (completion : JointTransverse→ℝ) (x : JointTransverse)
    (A : AnalyticAt ℝ completion x) :
    AnalyticAt ℝ (actualTemporalLaunchPrescribed n α completion) x := by
  have U : AnalyticAt ℝ (fun w : JointTransverse=>w.1) x:=analyticAt_fst
  have V : AnalyticAt ℝ (fun w : JointTransverse=>w.2) x:=analyticAt_snd
  have X : AnalyticAt ℝ (fun w : JointTransverse=>w.1.1) x:=analyticAt_fst.comp U
  have Y : AnalyticAt ℝ (fun w : JointTransverse=>w.1.2.2) x:=analyticAt_snd.comp (analyticAt_snd.comp U)
  have E : AnalyticAt ℝ (fun w : JointTransverse=>w.2.2.1) x:=analyticAt_fst.comp (analyticAt_snd.comp V)
  have L : AnalyticAt ℝ (fun w : JointTransverse=>1+α*w.1.1) x :=
    analyticAt_const.add (analyticAt_const.mul X)
  have C : AnalyticAt ℝ (fun w : JointTransverse=>(n:ℝ)*w.1.2.2) x :=
    analyticAt_const.mul Y
  have T : AnalyticAt ℝ (fun w : JointTransverse=>sourceTLaunch n w.2.2.1 α w.1.1 w.1.2.2) x := by
    unfold sourceTLaunch launchHarmonic
    exact E.mul ((L.mul (Real.analyticAt_cos.comp C)).div_const (c:=(n:ℝ)))
  have Q : (fun w : JointTransverse=>-deriv (sourceTLaunch n w.2.2.1 α w.1.1) w.1.2.2)=
      fun w=>w.2.2.1*((1+α*w.1.1)*Real.sin ((n:ℝ)*w.1.2.2)) := by
    funext w
    rw [(original_actual_source_launch_derivatives n hn 0 w.2.2.1 α w.1.1 w.1.2.2).2.deriv]
    ring
  have QA : AnalyticAt ℝ (fun w : JointTransverse=>-deriv (sourceTLaunch n w.2.2.1 α w.1.1) w.1.2.2) x := by
    rw [Q]
    exact E.mul (L.mul (Real.analyticAt_sin.comp C))
  apply AnalyticAt.pi
  intro i
  unfold actualTemporalLaunchPrescribed originalTemporalLaunchTarget
  split
  · exact analyticAt_const
  · split
    · exact T
    · split
      · exact QA
      · split
        · exact A
        · exact analyticAt_const

#print axioms source_temporal_launch_prescribed_joint_analytic
end
end SAQG.Sections.Gravity.MaterialExterior
