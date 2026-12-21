import CK.ActualTemporalControlPatches
import CK.DerivativeTransport
/-! The angular translate leaves both passive quadratic-drive controls
fixed. Native chart coordinates are transported by true affine
translations, so all physical jets read the same linear deck rate. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder ParameterCircle
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.CompactReference
open Set Filter Matrix Metric ContinuousLinearMap
open scoped Topology Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1000000

def nativeJointAngleStep : TX JointTransverse := (0,((0,0,2*Real.pi),0))

def nativePhysicalAngleStep : TX StageSpace := (0,0,0,2*Real.pi)

def temporalTransverseAngleStep : StageSpace := (0,0,2*Real.pi)

theorem original_native_temporal_joint_chart_deck (q : JointLift) :
    nativeParameterChart tOriginalOrder (ParameterCircle.deck q) =
      nativeParameterChart tOriginalOrder q + nativeJointAngleStep := by
  rcases q with ⟨⟨l,k⟩,y⟩
  change (l 0,(l 1,l 2,y+2*Real.pi),k) = (l 0,(l 1,l 2,y),k)+nativeJointAngleStep
  simp [nativeJointAngleStep,Prod.add_def]

theorem original_native_temporal_joint_chart_deck_back (q : JointLift) :
    nativeParameterChart tOriginalOrder (ParameterCircle.deckBack q) =
      nativeParameterChart tOriginalOrder q - nativeJointAngleStep := by
  rcases q with ⟨⟨l,k⟩,y⟩
  change (l 0,(l 1,l 2,y-2*Real.pi),k) = (l 0,(l 1,l 2,y),k)-nativeJointAngleStep
  simp [nativeJointAngleStep,Prod.sub_def]

theorem original_native_joint_angle_keeps_control (q : TX JointTransverse) :
    (q+nativeJointAngleStep).2.2=q.2.2 ∧
      passiveOriginalPoint (q+nativeJointAngleStep)=passiveOriginalPoint q+nativePhysicalAngleStep := by
  rcases q with ⟨t,⟨x,z,y⟩,k⟩
  exact ⟨add_zero _,by simp [passiveOriginalPoint,nativeJointAngleStep,nativePhysicalAngleStep,Prod.add_def]⟩

theorem original_native_control_rhs_prescribed_forcing_returns
    (g : TX StageSpace→CKForcing)
    (D : ∀ q,g (q+nativePhysicalAngleStep)=g q) (τ : ℝ×ℝ) (q : TX StageSpace) :
    temporalQuadraticForcing g τ (q+nativePhysicalAngleStep)=temporalQuadraticForcing g τ q := by
  unfold temporalQuadraticForcing
  rw [D]
  simp [nativePhysicalAngleStep,Prod.add_def]

theorem original_actual_packed_temporal_jet_eq
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (u : Fin 3→P) (X : TX P→MovingInput) (q : TX P) (H : AnalyticAt ℝ X q) :
    temporalArgsLower (readArgs u (state (physExt u X) q)) = actualTemporalLowerJet u X q := by
  let V:=readPartial X evolutionAxis
  let W:=fun i=>readPartial X (transverseAxis (u i))
  have J : fderiv ℝ (physExt u X) q =
      (fderiv ℝ X q).prod ((fderiv ℝ V q).prod (fderiv ℝ (fun z=>fun i=>W i z) q)) :=
    (H.differentiableAt.hasFDerivAt.prodMk
      ((original_ck_partial_analytic H evolutionAxis).differentiableAt.hasFDerivAt.prodMk
      (AnalyticAt.pi (fun i=>original_ck_partial_analytic H (transverseAxis (u i)))).differentiableAt.hasFDerivAt)).fderiv
  have JA (d : TX P) (i : Fin 3) :
      fderiv ℝ (fun z=>fun i=>W i z) q d i=readPartial (W i) d q := by
    have A := (AnalyticAt.pi (fun i=>original_ck_partial_analytic H (transverseAxis (u i)))).differentiableAt
    have B := ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>MovingInput) i).hasFDerivAt.comp q A.hasFDerivAt).fderiv
    exact (congrArg (fun L : TX P→L[ℝ]MovingInput=>L d) B).symm
  have S (i : Fin 3) : spaceDeriv (physExt u X) q (u i)=
      (readPartial X (transverseAxis (u i)) q,
       readPartial V (transverseAxis (u i)) q,fun k=>readPartial (W k) (transverseAxis (u i)) q) := by
    change fderiv ℝ (physExt u X) q (0,u i)=_
    rw [J]
    exact Prod.ext rfl (Prod.ext rfl (funext (JA (0,u i))))
  unfold temporalArgsLower readArgs state actualTemporalLowerJet
  dsimp only
  simp_rw [S]
  rfl

theorem original_temporal_lower_jet_transports_back
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (u : Fin 3→P) (d : TX P) {X : TX P→MovingInput} {q : TX P}
    (A : AnalyticAt ℝ X q) :
    actualTemporalLowerJet u (affineTransport (-d) (-angleIncrement) X) (q-d)=
      ⟨registeredDeckInverse (actualTemporalLowerJet u X q).point,
       registeredDeckRate (actualTemporalLowerJet u X q).sRate,
       fun i=>registeredDeckRate ((actualTemporalLowerJet u X q).spatialRate i),
       fun i k=>registeredDeckRate ((actualTemporalLowerJet u X q).spatialSecond i k),
       fun i=>registeredDeckRate ((actualTemporalLowerJet u X q).mixedSecond i)⟩ := by
  unfold actualTemporalLowerJet readPartial
  have H₀ : affineTransport (-d) (-angleIncrement) X (q-d)=registeredDeckInverse (X q) := by
    rw [actual_deck_inverse_affine_read]
    unfold affineTransport
    rw [sub_neg_eq_add,sub_add_cancel, sub_eq_add_neg]
  have H₁ (v : TX P) := affineTransport_first (-d) (-angleIncrement) A.differentiableAt v
  have H₂ (v w : TX P) := affineTransport_second (-d) (-angleIncrement) A v w
  simp only [←sub_eq_add_neg] at H₁ H₂
  simp_rw [H₀,H₁,H₂]
  rfl

#print axioms original_native_temporal_joint_chart_deck
#print axioms original_native_control_rhs_prescribed_forcing_returns
#print axioms original_actual_packed_temporal_jet_eq
#print axioms original_temporal_lower_jet_transports_back
end
end SAQG.Sections.Gravity.MaterialExterior
