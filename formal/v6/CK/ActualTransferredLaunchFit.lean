import CK.ActualTransferredTemporalLaunch
import CK.AnalyticLaunchFamily
/-! Analytic recalibration of the exact completed temporal launch rows
on the previously constructed x-history. This fixes all thirteen rows
at once on the same branch as the genuine quiet seed. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024
attribute [local irreducible] literalTemporalLaunchRows literalTemporalLaunchDiffMat analyticCKMatrix

def originalTemporalLaunchTarget (n : ℕ) (ε α x y completion : ℝ) : FieldOffsets :=
  fun i=>if i=0 then -1 else if i=10 then sourceTLaunch n ε α x y
    else if i=11 then -deriv (sourceTLaunch n ε α x) y else if i=12 then completion else 0

theorem original_temporal_launch_differential_is_a_continuous_equivalence
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (v : FieldOffsets)
    (R : (analyticCKMatrix p (launchRowsAtVelocity p j v) N).det≠0) :
    ∃ D : FieldOffsets≃L[ℝ]FieldOffsets,
      HasFDerivAt (literalTemporalLaunchRows p j N) D.toContinuousLinearMap v := by
  let M:=literalTemporalLaunchDiffMat p j N v
  have Munit : IsUnit M := M.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (original_temporal_launch_exact_rank p j N v R))
  let E : FieldOffsets≃ₗ[ℝ]FieldOffsets := LinearEquiv.ofBijective M.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr Munit,Matrix.mulVec_surjective_iff_isUnit.mpr Munit⟩
  let D : FieldOffsets≃L[ℝ]FieldOffsets:=E.toContinuousLinearEquiv
  have eq : D.toContinuousLinearMap=M.mulVecLin.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro w
    rfl
  have H : HasFDerivAt (literalTemporalLaunchRows p j N) M.mulVecLin.toContinuousLinearMap v :=
    original_temporal_launch_has_actual_velocity_differential p j N v
  exact ⟨D,H.congr_fderiv eq.symm⟩

theorem original_actual_transferred_x_slice_recalibrates_temporal_launch
    (p : ChartParameters) (prior : JointLift→MovingInput) (d : Fin 3→JointTransverse)
    (N : JointTransverse→Tangent) (r : JointTransverse→FieldOffsets)
    (x : JointTransverse) (seed : FieldOffsets)
    (P : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder x))
    (NA : AnalyticTangent N x) (RA : AnalyticAt ℝ r x)
    (FA : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (actualIncomingPosition tOriginalOrder prior x))
    (MA : let j:=actualIncomingTemporalLaunchJet prior d x
      AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2))
    (Fit : literalTemporalLaunchRows p (actualIncomingTemporalLaunchJet prior d x) (N x) seed=r x)
    (Rank : (analyticCKMatrix p (launchRowsAtVelocity p (actualIncomingTemporalLaunchJet prior d x) seed) (N x)).det≠0) :
    ∃ V : JointTransverse→FieldOffsets, AnalyticAt ℝ V x ∧ V x=seed ∧
      (∀ᶠ q in 𝓝 x,literalTemporalLaunchRows p (actualIncomingTemporalLaunchJet prior d q) (N q) (V q)=r q) ∧
      ∀ W : JointTransverse→FieldOffsets,ContinuousAt W x → W x=seed →
        (∀ᶠ q in 𝓝 x,literalTemporalLaunchRows p (actualIncomingTemporalLaunchJet prior d q) (N q) (W q)=r q) →
        V=ᶠ[𝓝 x]W := by
  let J:=actualIncomingTemporalLaunchJet prior d
  let F:=fun z : JointTransverse×FieldOffsets=>literalTemporalLaunchRows p (J z.1) (N z.1) z.2
  have A : AnalyticAt ℝ F (x,seed) :=
    original_actual_transferred_temporal_launch_jointly_analytic p prior d N x seed P NA FA MA
  obtain ⟨D,HD⟩:=original_temporal_launch_differential_is_a_continuous_equivalence p (J x) (N x) seed Rank
  let K : FieldOffsets→L[ℝ] JointTransverse×FieldOffsets:=ContinuousLinearMap.inr ℝ JointTransverse FieldOffsets
  have U : HasFDerivAt (fun v : FieldOffsets=>(x,v)) K seed := by
    simpa [K] using (K.hasFDerivAt (x:=seed)).const_add (x,0)
  have C : (fderiv ℝ F (x,seed)).comp K=D.toContinuousLinearMap :=
    (A.differentiableAt.hasFDerivAt.comp seed U).fderiv.symm.trans HD.fderiv
  exact actual_analytic_launch_family F r x seed D A RA Fit C

#print axioms original_temporal_launch_differential_is_a_continuous_equivalence
#print axioms original_actual_transferred_x_slice_recalibrates_temporal_launch
end
end SAQG.Sections.Gravity.MaterialExterior
