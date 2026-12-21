import Causal.Section12NativeTenWard
/-! A common small set of four independent slopes/widths contains arbitrary
padding neighbors. Varying the two exterior cuts individually removes all
gauge-containing mixed rows and identifies inherited endpoint phases. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 700000
def padLeftJ (J : JunctionArgs) : JunctionArgs :=
  (((J.1.1.1-J.2.1,J.1.1.2-J.2.1*J.1.2.1),(J.1.2.1,J.1.2.1)),(J.2.1,J.2.1))
def padRightJ (J : JunctionArgs) : JunctionArgs :=
  (((J.1.1.1+J.2.2,J.1.1.2+J.2.2*J.1.2.2),(J.1.2.2,J.1.2.2)),(J.2.2,J.2.2))
theorem left_pad_is_same (J : JunctionArgs) (c : ℝ) (α : RegisteredOpenHinge→ℝ) :
  matrixR (padLeftJ J) c α=matrixL J c α := by simp [matrixR,matrixL,padLeftJ]
theorem right_pad_is_same (J : JunctionArgs) (c : ℝ) (α : RegisteredOpenHinge→ℝ) :
  matrixL (padRightJ J) c α=matrixR J c α := by simp [matrixR,matrixL,padRightJ]

def purelyPhysical (A : EndpointQuadratic) := ∀ i j,A.mixed i j=if i=4 ∧ j=4 then A.mixed 4 4 else 0

theorem true_two_slope_phases : ∀ᶠ J : JunctionArgs in 𝓝 baseJunction,0<J.2.1→0<J.2.2→
    ∀ c : ℝ,0<c→∀ α β : RegisteredOpenHinge→ℝ,(∀ e,α (.new e)+β (.old e)=0)→
    purelyPhysical (matrixL J c α) ∧ purelyPhysical (matrixR J c β) ∧
    ∀ q : CutCoordinates,outgoingPhase (matrixL J c α) q+incomingPhase (matrixR J c β) q=0 := by
  have l : Tendsto padLeftJ (𝓝 baseJunction) (𝓝 baseJunction) := by
    have C : Continuous padLeftJ := by unfold padLeftJ;fun_prop
    have G : padLeftJ baseJunction=baseJunction := by norm_num [baseJunction,padLeftJ]
    simpa only [G] using (C.continuousAt (x:=baseJunction)).tendsto
  have r : Tendsto padRightJ (𝓝 baseJunction) (𝓝 baseJunction) := by
    have C : Continuous padRightJ := by unfold padRightJ;fun_prop
    have G : padRightJ baseJunction=baseJunction := by norm_num [baseJunction,padRightJ]
    simpa only [G] using (C.continuousAt (x:=baseJunction)).tendsto
  filter_upwards [native_two_slopes_ten_ward,l.eventually native_two_slopes_ten_ward,r.eventually native_two_slopes_ten_ward] with J H L R W V c h α β a
  let γ : RegisteredOpenHinge→ℝ := fun i=>match i with | .new e=> -α (.old e) | _=>0
  let σ : RegisteredOpenHinge→ℝ := fun i=>match i with | .old e=> -β (.new e) | _=>0
  have I := L W W c h γ α (by intro e;simp [γ])
  have K := R V V c h β σ (by intro e;simp [σ])
  rw [left_pad_is_same] at I;rw [right_pad_is_same] at K
  have M:=H W V c h α β a
  have P:=mixed_is_physical_only _ _ _ I M
  have Q:=mixed_is_physical_only _ _ _ M K
  exact ⟨P,Q,fun q=>phase_cancels_at_insertion _ _ q P Q (M q q q rfl rfl)⟩

#print axioms left_pad_is_same
#print axioms right_pad_is_same
#print axioms true_two_slope_phases
end
end SAQG.Causal.FacetTransport
