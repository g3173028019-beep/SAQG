import Causal.Section12SingleCutPhase
/-! The same single-cut G and true opposite-port kinetic coefficient give
the original finite tilted stationary action, with no fitted diagonal phase. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 620000
def leftClock (J : JunctionArgs) (c : ℝ) (α : RegisteredOpenHinge→ℝ) :=
  let o:=oldCut J;let p:=J.1.1
  (-1/(o.1*p.1*srcTiltedMixed (lateralRegistration o.1 p.1 o.2 p.2) c α))
private theorem middle_form_eq (b a : ℝ) : - (b*a^2/2)=a^2/(2*(-1/b)) := by
  by_cases z : b=0
  · simp [z]
  · field_simp [z] <;> ring

theorem tilted_measured_action_with_one_G : ∃ ε : ℝ,0<ε ∧ ∀ᶠ J : JunctionArgs in 𝓝 baseJunction,
    0<J.2.1→0<J.2.2→∀ c : ℝ,0<c→∀ A : SlopeAnchors,∀ x y : CutCoordinates,
    let a:=A.step (oldCut J) J.1.1
    stepQuadratic (matrixL J c a) x y=sourceG A ε c J.1.1 y-sourceG A ε c (oldCut J) x+
      (y 4-x 4)^2/(2*leftClock J c a) := by
  obtain ⟨ε,E,F⟩:=single_cut_inherited
  have T : Tendsto padLeftJ (𝓝 baseJunction) (𝓝 baseJunction) := by
    have C : Continuous padLeftJ := by unfold padLeftJ;fun_prop
    have G : padLeftJ baseJunction=baseJunction := by norm_num [baseJunction,padLeftJ]
    simpa only [G] using (C.continuousAt (x:=baseJunction)).tendsto
  refine ⟨ε,E,?_⟩
  filter_upwards [F,T.eventually F,true_two_slope_phases,common_native_branches] with J H K P B W V c h A x y
  let α:=A.step (oldCut J) J.1.1;let β:=A.step J.1.1 (newCut J)
  have O:= (H W V c h A y).1
  have I:= (K W W c h A x).2
  have S : newCut (padLeftJ J)=J.1.1 := by simp [newCut,padLeftJ]
  rw [S,left_pad_is_same] at I
  have I' : incomingPhase (matrixL J c α) x= -sourceG A ε c (oldCut J) x := I
  have R:= (P W V c h α β (by intro e;simp [α,β,SlopeAnchors.step])).1
  have b:=(B W V 0 0 0 0).1
  have r:=source_lateral_phase_split (x:=(oldCut J).1) (y:=J.1.1.1) (z:=(oldCut J).2) (r:=J.1.1.2) α b.closed b.exterior R x y
  change stepQuadratic (matrixL J c α) x y=incomingPhase (matrixL J c α) x+outgoingPhase (matrixL J c α) y-
    (oldCut J).1*J.1.1.1*srcTiltedMixed (lateralRegistration (oldCut J).1 J.1.1.1 (oldCut J).2 J.1.1.2) c α*(y 4-x 4)^2/2 at r
  change outgoingPhase (matrixL J c α) y=_ at O
  dsimp only;rw [r,I',O]
  let coeff:=(oldCut J).1*J.1.1.1*srcTiltedMixed (lateralRegistration (oldCut J).1 J.1.1.1 (oldCut J).2 J.1.1.2) c α
  let u:=sourceG A ε c (oldCut J) x;let v:=sourceG A ε c J.1.1 y
  change -u+v-coeff*(y 4-x 4)^2/2=v-u+(y 4-x 4)^2/(2*(-1/coeff))
  rw [←middle_form_eq];ring

#print axioms tilted_measured_action_with_one_G
end
end SAQG.Causal.FacetTransport
