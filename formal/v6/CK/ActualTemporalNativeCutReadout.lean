import CK.TemporalJointDeckTransform
/-! A second-order native time solution's true position/velocity traces
determine its whole literal lower argument on the physical Cauchy cut.
All tangential Hessian and mixed columns are differentiated from those
two traces; none is supplied as a free match. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open Set Filter Matrix Metric ContinuousLinearMap
open scoped Topology Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1250000

theorem original_temporal_native_trace_determines_initial_arguments
    (X : TX StageSpace→MovingInput) (a b : StageSpace→MovingInput) (y : ℝ)
    (A : AnalyticAt ℝ X (0,angularCenter tOriginalOrder y))
    (P : (fun z=>X (0,z))=ᶠ[𝓝 (angularCenter tOriginalOrder y)]a)
    (V : (fun z=>readPartial X evolutionAxis (0,z))=ᶠ[𝓝 (angularCenter tOriginalOrder y)]b) :
    readArgs temporalStages (state (physExt temporalStages X) (0,angularCenter tOriginalOrder y))=
      tInitialArgs a b y := by
  let x:=angularCenter tOriginalOrder y
  let K : StageSpace→L[ℝ]TX StageSpace:=ContinuousLinearMap.inr ℝ ℝ StageSpace
  let u:=temporalStages
  let F:=physExt u X
  let B:=materialInitialExt u a b
  have tang : ∀ᶠ z in 𝓝 x,∀ i : Fin 3,
      readPartial X (transverseAxis (u i)) (0,z)=fderiv ℝ a z (u i) := by
    have U : ∀ᶠ z in 𝓝 x,AnalyticAt ℝ X (K z) :=
      K.continuous.continuousAt.tendsto.eventually A.eventually_analyticAt
    filter_upwards [U,P.fderiv (𝕜:=ℝ)] with z h d
    have R := (h.differentiableAt.hasFDerivAt.comp z K.hasFDerivAt).fderiv
    intro i
    exact congrArg (fun L : StageSpace→L[ℝ]MovingInput=>L (u i)) (R.symm.trans d)
  have E : F ∘ K=ᶠ[𝓝 x]B := by
    filter_upwards [P,V,tang] with z a b c
    exact Prod.ext a (Prod.ext b (funext c))
  have U := physical_enlarged_analytic u A
  have D : spaceDeriv F (0,x)=fderiv ℝ B x :=
    ((U.differentiableAt.hasFDerivAt.comp x K.hasFDerivAt).fderiv).symm.trans (E.fderiv_eq (𝕜:=ℝ))
  change readArgs u ((0,x),F (0,x),spaceDeriv F (0,x))=readArgs u ((0,x),B x,fderiv ℝ B x)
  rw [D,show F (0,x)=B x from E.eq_of_nhds]

theorem original_temporal_native_trace_determines_lower_jet
    (X : TX StageSpace→MovingInput) (a b : StageSpace→MovingInput) (y : ℝ)
    (A : AnalyticAt ℝ X (0,angularCenter tOriginalOrder y))
    (P : (fun z=>X (0,z))=ᶠ[𝓝 (angularCenter tOriginalOrder y)]a)
    (V : (fun z=>readPartial X evolutionAxis (0,z))=ᶠ[𝓝 (angularCenter tOriginalOrder y)]b) :
    actualTemporalLowerJet temporalStages X (0,angularCenter tOriginalOrder y)=
      temporalArgsLower (tInitialArgs a b y) := by
  rw [←original_actual_packed_temporal_jet_eq _ _ _ A,
    original_temporal_native_trace_determines_initial_arguments X a b y A P V]

theorem actual_native_readPartial_commute_with_second_fderiv
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {X : TX P→MovingInput} {q : TX P} (A : AnalyticAt ℝ X q) (u v : TX P) :
    readPartial (readPartial X u) v q = fderiv ℝ (fderiv ℝ X) q u v := by
  let L : (TX P→L[ℝ]MovingInput)→L[ℝ]MovingInput := ContinuousLinearMap.apply ℝ MovingInput u
  have E : readPartial (readPartial X u) v q = fderiv ℝ (fderiv ℝ X) q v u :=
    congrArg (fun J : TX P→L[ℝ]MovingInput=>J v)
      ((L.hasFDerivAt.comp q A.fderiv.differentiableAt.hasFDerivAt).fderiv)
  exact E.trans (A.contDiffAt.isSymmSndFDerivAt_of_omega _ _)

#print axioms original_temporal_native_trace_determines_initial_arguments
#print axioms original_temporal_native_trace_determines_lower_jet
#print axioms actual_native_readPartial_commute_with_second_fderiv
end
end SAQG.Sections.Gravity.MaterialExterior
