import CK.RegisteredReturns
import Gravity.MaterialCKMeasuredMatrixDeck
/-! The affine deck acts on native first and second derivatives by its
actual linear rate, and on the state slot by the true affine shift. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder
open Set Filter
open scoped Topology Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 700000
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

def angleIncrement : MovingInput := ((0,0,0,2*Real.pi),0)
theorem actual_deck_affine_read (q : MovingInput) :
    registeredDeck q=literalDeckRateCLM q+angleIncrement := by
  apply Prod.ext
  · rcases q with ⟨⟨t,x,z,y⟩,v⟩;simp [registeredDeck,literalDeckRateCLM,angleIncrement,ct,cx,cz,cy,Prod.add_def]
  · change registeredDeckOffsets q.2=registeredDeckOffsets q.2+0;rw [add_zero]
theorem actual_deck_inverse_affine_read (q : MovingInput) :
    registeredDeckInverse q=literalDeckRateCLM q-angleIncrement := by
  apply Prod.ext
  · rcases q with ⟨⟨t,x,z,y⟩,v⟩;simp [registeredDeckInverse,literalDeckRateCLM,angleIncrement,ct,cx,cz,cy,Prod.sub_def]
  · change registeredDeckOffsets q.2=registeredDeckOffsets q.2-0;rw [sub_zero]

def affineTransport (d : D) (b : MovingInput) (X : D→MovingInput) (q : D) :=
  literalDeckRateCLM (X (q-d))+b

theorem affineTransport_first (d : D) (b : MovingInput) {X : D→MovingInput} {p : D}
    (U : DifferentiableAt ℝ X p) (v : D) :
    fderiv ℝ (affineTransport d b X) (p+d) v=literalDeckRateCLM (fderiv ℝ X p v) := by
  let A := ContinuousLinearMap.id ℝ D
  have P : HasFDerivAt (fun q : D=>q-d) A (p+d) := (hasFDerivAt_id (p+d)).sub_const d
  have E : DifferentiableAt ℝ X (p+d-d) := by rwa [add_sub_cancel_right]
  have K := ((literalDeckRateCLM.hasFDerivAt.comp _ (E.hasFDerivAt.comp (f:=fun q : D=>q-d) (p+d) P)).add_const b).fderiv
  change fderiv ℝ (affineTransport d b X) (p+d) = _ at K
  rw [K];change literalDeckRateCLM (fderiv ℝ X (p+d-d) v)=_;rw [add_sub_cancel_right]

theorem affineTransport_second (d : D) (b : MovingInput) {X : D→MovingInput} {p : D}
    (U : AnalyticAt ℝ X p) (v w : D) :
    fderiv ℝ (fun z=> fderiv ℝ (affineTransport d b X) z v) (p+d) w=
      literalDeckRateCLM (fderiv ℝ (fun z=>fderiv ℝ X z v) p w) := by
  let Y := fun z=>fderiv ℝ X z v
  have Yd : DifferentiableAt ℝ Y p :=
    ((ContinuousLinearMap.apply ℝ MovingInput v).analyticAt _ |>.comp U.fderiv).differentiableAt
  have T : Tendsto (fun z : D=>z-d) (𝓝 (p+d)) (𝓝 p) := by
    have C : Continuous (fun z : D=>z-d):=continuous_id.sub continuous_const
    simpa only [add_sub_cancel_right] using (C.continuousAt (x:=p+d)).tendsto
  have E : (fun z=>fderiv ℝ (affineTransport d b X) z v) =ᶠ[𝓝 (p+d)] affineTransport d 0 Y := by
    filter_upwards [T.eventually U.eventually_analyticAt] with z H
    have G:=affineTransport_first d b H.differentiableAt v
    rw [sub_add_cancel] at G
    simpa [affineTransport,Y] using G
  rw [E.fderiv_eq];exact affineTransport_first d 0 Yd w

theorem temporal_lower_jet_transports {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (u : Fin 3→P) (d : TX P) {X : TX P→MovingInput} {q : TX P} (U : AnalyticAt ℝ X q) :
    actualTemporalLowerJet u (affineTransport d angleIncrement X) (q+d)=
      registeredCKLowerJet (actualTemporalLowerJet u X q) := by
  unfold actualTemporalLowerJet registeredCKLowerJet readPartial
  have R (v : MovingInput) : literalDeckRateCLM v=registeredDeckRate v:=rfl
  have H₀ : affineTransport d angleIncrement X (q+d)=registeredDeck (X q) := by
    rw [actual_deck_affine_read];unfold affineTransport;rw [add_sub_cancel_right]
  have H₁ (v : TX P) := affineTransport_first d angleIncrement U.differentiableAt v
  have H₂ (v w : TX P) := affineTransport_second d angleIncrement U v w
  simp_rw [H₀,H₁,H₂,R]

#print axioms affineTransport_first
#print axioms affineTransport_second
#print axioms temporal_lower_jet_transports
end
end SAQG.Sections.Gravity.MaterialExterior
