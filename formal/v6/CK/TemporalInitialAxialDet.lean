import CK.TemporalInitialAxialRows
import Gravity.Section09AxialLiftedPhysicalReadback

/-! Exact lift:axial determinant after the real spatial/temporal splice.
The spatial premise below is a measured first-velocity Cauchy
condition on the incoming spatial solution, not on its accelerations. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1550000

/-- The manuscript's spatial preparation, in its incoming measured
z,x,y slot order. This is checked separately for any chosen prior. -/
def IncomingSpatialAxialLaunch (p : ChartParameters) (J : LowerCKJet) (n : ℕ)
    (δ y : ℝ) : Prop :=
  covectorP (movingActualMark p) (J.point,J.spatialRate 2) (J.spatialRate 0)=
    sourceZLaunch n δ y ∧
  localJetQ (movingActualMark p) J.angular (J.spatialRate 0)=
    -deriv (sourceZLaunch n δ) y

theorem original_exact_actual_axial_det_from_cut_columns (p : ChartParameters)
    (X : TX StageSpace→MovingInput) (a : TX StageSpace) (n : ℕ) (ε δ y : ℝ)
    (hn : n≠0) :
    let d:=nativeTemporalAxialFrame
    let P:=actualMovingMarkP p X (d 3) a
    let Q:=actualMovingMarkQ p X (d 3) a
    let Xt:=fderiv ℝ X a (d 0)
    let Xz:=fderiv ℝ X a (d 2)
    P Xt=sourceTLaunch n ε 0 0 y →
    Q Xt=ε*Real.sin ((n:ℝ)*y) →
    P Xz=sourceZLaunch n δ y →
    Q Xz= -deriv (sourceZLaunch n δ) y →
    actualMovingMarkAxialDet p X d a= -(ε*δ/(n:ℝ)) := by
  intro d P Q Xt Xz pt qt pz qz
  change P Xt*Q Xz-P Xz*Q Xt=_
  rw [pt,qt,pz,qz,(original_actual_source_launch_derivatives n hn δ ε 0 0 y).1.deriv]
  have unit : Real.cos ((n:ℝ)*y)*Real.cos ((n:ℝ)*y)+
      Real.sin ((n:ℝ)*y)*Real.sin ((n:ℝ)*y)=1 := by
    rw [←sq,←sq,add_comm,Real.sin_sq_add_cos_sq]
  have eq := SAQG.MaterialLift.axial_det ε δ (1/(n:ℝ)) (Real.cos ((n:ℝ)*y))
    (Real.sin ((n:ℝ)*y)) unit
  simp only [sourceTLaunch,launchHarmonic,sourceZLaunch,zero_mul,add_zero,one_mul,div_eq_mul_inv] at eq ⊢
  rw [←eq]
  ring

theorem original_controlled_temporal_actual_axial_det_with_spatial_launch
    (p : ChartParameters) (prior : JointLift→MovingInput) (V : JointTransverse→FieldOffsets)
    (N : Tangent) (k : PreparationParameters) (n : ℕ) (hn : n≠0) (α c y : ℝ)
    (X : TX StageSpace→MovingInput) :
    let x:=angularCenter tOriginalOrder y
    let a : TX StageSpace:=(0,x)
    let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs (x,k)
    let v₀:=freezeTemporalVelocity p prior V k
    let A₀:=freezeTemporalPosition prior k
    AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder (x,k)) →
    AnalyticAt ℝ v₀ x →
    AnalyticAt ℝ X a →
    (fun z=>X (0,z))=ᶠ[𝓝 x] A₀ →
    (fun z=>readPartial X evolutionAxis (0,z))=ᶠ[𝓝 x] v₀ →
    AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) J.point →
    (offsetDecodedMatrix p J.point).det≠0 →
    AnalyticAt ℝ (movingActualMark p) (J.point,J.spatialRate 2) →
    literalTemporalLaunchRows p J N (V (x,k))=originalTemporalLaunchTarget n k.2.1 α 0 y c →
    IncomingSpatialAxialLaunch p J n k.1 y →
    actualMovingMarkAxialDet p X nativeTemporalAxialFrame a= -(k.2.1*k.1/(n:ℝ)) ∧
      (k.2.1≠0→k.1≠0→actualMovingMarkAxialDet p X nativeTemporalAxialFrame a≠0) := by
  intro x a J v₀ A₀ hp hv ha hX hV hf hd hm fit hz
  obtain ⟨pt,qt,pz,qz⟩:=original_controlled_temporal_axial_rows_on_cut p prior V N k n hn α c y X
    hp hv ha hX hV hf hd hm fit
  have B : sourceTLaunch n k.2.1 α 0 y=sourceTLaunch n k.2.1 0 0 y := by
    simp [sourceTLaunch,launchHarmonic]
  have det := original_exact_actual_axial_det_from_cut_columns p X a n k.2.1 k.1 y hn
    (pt.trans B) qt (pz.trans hz.1) (qz.trans hz.2)
  refine ⟨det,fun he hd=>?_⟩
  rw [det]
  exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero he hd) (by exact_mod_cast hn))

/-- No choice of the control parameter changes this matrix: only the
literal frozen spatial and temporal first data, and the angular second
derivative obtained from that same frozen position, enter. -/
theorem original_controlled_axial_det_same_for_equal_measured_lower
    (p : ChartParameters) (X Y : TX StageSpace→MovingInput) (a : TX StageSpace)
    (AX : AnalyticAt ℝ X a) (AY : AnalyticAt ℝ Y a)
    (XMark : AnalyticAt ℝ (movingActualMark p)
      ((actualTemporalLowerJet temporalStages X a).point,(actualTemporalLowerJet temporalStages X a).spatialRate 2))
    (E : actualTemporalLowerJet temporalStages X a=actualTemporalLowerJet temporalStages Y a) :
    actualMovingMarkAxialDet p X nativeTemporalAxialFrame a =
      actualMovingMarkAxialDet p Y nativeTemporalAxialFrame a := by
  have YMark : AnalyticAt ℝ (movingActualMark p)
      ((actualTemporalLowerJet temporalStages Y a).point,(actualTemporalLowerJet temporalStages Y a).spatialRate 2) := by
    rwa [←E]
  obtain ⟨PX,QX⟩ := original_actual_moving_axial_covectors_match_temporal_lower p X a AX XMark
  obtain ⟨PY,QY⟩ := original_actual_moving_axial_covectors_match_temporal_lower p Y a AY YMark
  have A : fderiv ℝ X a (nativeTemporalAxialFrame 0)=fderiv ℝ Y a (nativeTemporalAxialFrame 0) :=
    congrArg LowerCKJet.sRate E
  have B : fderiv ℝ X a (nativeTemporalAxialFrame 2)=fderiv ℝ Y a (nativeTemporalAxialFrame 2) :=
    congrArg (fun J : LowerCKJet=>J.spatialRate 1) E
  unfold actualMovingMarkAxialDet
  rw [PX,QX,PY,QY,E,A,B]

/-- The controlled sheets have the same first-velocity preparation;
their common actual position/velocity traces therefore recover the
same entire lower jet, including the required angular second jet. -/
theorem original_controlled_axial_det_unchanged_on_same_frozen_cut
    (p : ChartParameters) (X Y : TX StageSpace→MovingInput)
    (X₀ V₀ : StageSpace→MovingInput) (y : ℝ) :
    let x:=angularCenter tOriginalOrder y
    let a : TX StageSpace:=(0,x)
    AnalyticAt ℝ X a → AnalyticAt ℝ Y a →
    AnalyticAt ℝ (movingActualMark p)
      ((actualTemporalLowerJet temporalStages X a).point,(actualTemporalLowerJet temporalStages X a).spatialRate 2) →
    (fun z=>X (0,z))=ᶠ[𝓝 x] X₀ →
    (fun z=>Y (0,z))=ᶠ[𝓝 x] X₀ →
    (fun z=>readPartial X evolutionAxis (0,z))=ᶠ[𝓝 x] V₀ →
    (fun z=>readPartial Y evolutionAxis (0,z))=ᶠ[𝓝 x] V₀ →
    actualMovingMarkAxialDet p X nativeTemporalAxialFrame a=
      actualMovingMarkAxialDet p Y nativeTemporalAxialFrame a := by
  intro x a AX AY M PX PY VX VY
  have A:=original_temporal_native_trace_determines_lower_jet X X₀ V₀ y AX PX VX
  have B:=original_temporal_native_trace_determines_lower_jet Y X₀ V₀ y AY PY VY
  exact original_controlled_axial_det_same_for_equal_measured_lower p X Y a AX AY M (A.trans B.symm)

#print axioms original_controlled_axial_det_unchanged_on_same_frozen_cut
/-- This is the same determinant in the physical eleven-row
Hamilton site's actual ambient-offset carrier. -/
theorem original_temporal_axial_det_in_physical_Hamilton_carrier
    (p : ChartParameters) (X : TX StageSpace→MovingInput) (a : TX StageSpace)
    (A : AnalyticAt ℝ X a)
    (M : AnalyticAt ℝ (movingActualMark p)
      ((actualTemporalLowerJet temporalStages X a).point,(actualTemporalLowerJet temporalStages X a).spatialRate 2)) :
    actualMovingMarkAxialDet p (fun q : MovingInput=>X q.1) originalMaterialSpacetimeDirections (a,0)=
      actualMovingMarkAxialDet p X nativeTemporalAxialFrame a := by
  have axes : (fun i=>(originalMaterialSpacetimeDirections i).1)=nativeTemporalAxialFrame := by
    funext i
    fin_cases i <;> rfl
  exact (original_actual_offset_free_axial_det p X (a,0) A M).trans (by rw [axes])

#print axioms original_temporal_axial_det_in_physical_Hamilton_carrier
#print axioms original_exact_actual_axial_det_from_cut_columns
#print axioms original_controlled_temporal_actual_axial_det_with_spatial_launch
#print axioms original_controlled_axial_det_same_for_equal_measured_lower
end
end SAQG.Sections.Gravity.MaterialExterior
