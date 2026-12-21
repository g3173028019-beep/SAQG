import CK.ActualSequentialFieldTrace
import Gravity.MaterialAnalyticConnectionDecode
import Gravity.MaterialCKPhysicalSecondDeck
/-! Retain the specified affine spacetime rate while realizing the chosen
true laboratory and compact target velocity. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

private theorem move_anchor_algebra {A E R : Type*} [AddMonoid A] [AddCommGroup E] [AddMonoid R]
    (F : A×E→R) (addF : ∀ v w, F (v+w)=F v+F w)
    (u : A) (v m : E) (h : F (0,m)=F (u,0)) :
    F (u,v-m)=F (0,v) := by
  have e₁ : (u,v-m)=(u,0)+(0,v-m) := by simp [Prod.add_def]
  have e₂ : ((0,m):A×E)+(0,v-m)=(0,v) := by
    apply Prod.ext
    · exact zero_add _
    · change m+(v-m)=v
      rw [add_comm,sub_add_cancel]
  rw [e₁,addF,←h,←addF]
  exact congrArg F e₂

def nativeStageRateAnchor (p : ChartParameters) (q : MovingInput) (u : Spacetime) : FieldOffsets :=
  decodedOffsetLift p q (actualChartVelocity p q (u,0))

def nativeOrdinaryLaunchVelocity (p : ChartParameters) (q : MovingInput) (u : Spacetime) (v : FieldOffsets) : MovingInput :=
  (u,v-nativeStageRateAnchor p q u)

private theorem native_stage_anchor_decodes
    (p : ChartParameters) (q : MovingInput) (u : Spacetime)
    (A : AnalyticAt ℝ (movingU p) q)
    (D : (offsetDecodedMatrix p q).det≠0) :
    actualChartVelocity p q (0,nativeStageRateAnchor p q u)=actualChartVelocity p q (u,0) := by
  exact decoded_offset_lift_surjective p q (actualChartVelocity p q (u,0)) A
    (actual_moving_body_tangent p q (u,0) A) D

private theorem actual_chart_velocity_add_explicit
    (p : ChartParameters) (q a b : MovingInput) :
    actualChartVelocity p q (a+b)=actualChartVelocity p q a+actualChartVelocity p q b :=
  targetVelocity_add (movingLaboratory p) (movingU p) (movingInv p) a b q

theorem actual_native_ordinary_launch_realizes_physical_target
    (p : ChartParameters) (q : MovingInput) (u : Spacetime) (v : FieldOffsets)
    (A : AnalyticAt ℝ (movingU p) q)
    (D : (offsetDecodedMatrix p q).det≠0) :
    (nativeOrdinaryLaunchVelocity p q u v).1=u ∧
    actualChartVelocity p q (nativeOrdinaryLaunchVelocity p q u v)=actualChartVelocity p q (offsetDirection v) := by
  exact ⟨rfl,move_anchor_algebra (actualChartVelocity p q) (actual_chart_velocity_add_explicit p q)
    u v (nativeStageRateAnchor p q u) (native_stage_anchor_decodes p q u A D)⟩

private theorem analytic_native_anchor_components
    (p : ChartParameters) (q : MovingInput) (u : Spacetime)
    (FA : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (D : (offsetDecodedMatrix p q).det≠0) :
    ∀ i,AnalyticAt ℝ (fun z=>nativeStageRateAnchor p z u i) q := by
  have V : AnalyticTangent (fun z=>actualChartVelocity p z (u,0)) q :=
    targetVelocity_analytic FA.lab FA.compact FA.inverse (u,0)
  have M := (actual_decoded_matrix_analytic p q FA).nonsing_inv D
  intro i
  unfold nativeStageRateAnchor decodedOffsetLift
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.analyticAt_fun_sum Finset.univ fun k _=>
    (M i k).mul (analytic_tangent_reading V k)

theorem actual_native_ordinary_launch_velocity_is_analytic
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : ChartParameters) (pos : Y→MovingInput) (vo : Y→FieldOffsets)
    (u : Spacetime) (x : Y) (PA : AnalyticAt ℝ pos x) (VA : AnalyticAt ℝ vo x)
    (FA : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (pos x))
    (D : (offsetDecodedMatrix p (pos x)).det≠0) :
    AnalyticAt ℝ (fun q=>nativeOrdinaryLaunchVelocity p (pos q) u (vo q)) x := by
  have W : AnalyticAt ℝ (fun z=>nativeStageRateAnchor p z u) (pos x) :=
    AnalyticAt.pi (analytic_native_anchor_components p (pos x) u FA D)
  have I : AnalyticAt ℝ (fun q=>nativeStageRateAnchor p (pos q) u) x:=W.comp (f:=pos) PA
  exact (analyticAt_const : AnalyticAt ℝ (fun _ : Y=>u) x).prod (VA.sub I)

private theorem actual_chart_offset_velocity_injective
    (p : ChartParameters) (q : MovingInput) (D : (offsetDecodedMatrix p q).det≠0) :
    Function.Injective (fun w : FieldOffsets=>actualChartVelocity p q (0,w)) := by
  intro a b e
  change offsetTangentLinear p q a=offsetTangentLinear p q b at e
  have T : offsetDecodedMatrix p q *ᵥ a=offsetDecodedMatrix p q *ᵥ b := by
    rw [offsetDecodedMatrix_eval,offsetDecodedMatrix_eval,e]
  exact (Matrix.mulVec_injective_iff_isUnit.mpr
    ((offsetDecodedMatrix p q).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr D))) T

theorem actual_native_ordinary_launch_obeys_registered_return
    (p : ChartParameters) (q : MovingInput) (u : Spacetime) (v : FieldOffsets)
    (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (B : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (registeredDeck q))
    (D : (offsetDecodedMatrix p q).det≠0)
    (E : (offsetDecodedMatrix p (registeredDeck q)).det≠0) :
    nativeOrdinaryLaunchVelocity p (registeredDeck q) u (originalRegisteredOffsetTwist v)=
      registeredDeckRate (nativeOrdinaryLaunchVelocity p q u v) := by
  have W (w : MovingInput) :
      actualChartVelocity p (registeredDeck q) (registeredDeckRate w)=
        physicalDeckTangent (actualChartVelocity p q w) :=
    original_material_chart_velocity_deck p q w A B
  have Z (a : FieldOffsets) : registeredDeckRate (0,a)=(0,originalRegisteredOffsetTwist a) := rfl
  have U : registeredDeckRate (u,0)=(u,0) := by
    apply Prod.ext
    · rfl
    · exact map_zero originalRegisteredOffsetTwist
  have H : nativeStageRateAnchor p (registeredDeck q) u=originalRegisteredOffsetTwist (nativeStageRateAnchor p q u) := by
    apply actual_chart_offset_velocity_injective p (registeredDeck q) E
    dsimp only
    rw [native_stage_anchor_decodes p (registeredDeck q) u B.compact E,←Z,W,
      native_stage_anchor_decodes p q u A.compact D,←W, U]
  apply Prod.ext
  · rfl
  · change originalRegisteredOffsetTwist v-nativeStageRateAnchor p (registeredDeck q) u=
      originalRegisteredOffsetTwist (v-nativeStageRateAnchor p q u)
    rw [H,map_sub]

#print axioms actual_native_ordinary_launch_realizes_physical_target
#print axioms actual_native_ordinary_launch_velocity_is_analytic
#print axioms actual_native_ordinary_launch_obeys_registered_return
end
end SAQG.Sections.Gravity.MaterialExterior
