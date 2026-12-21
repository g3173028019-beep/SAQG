import Causal.Section12TiltedGaugeSplit
import Causal.Section12TrueTiltedAction
/-! The actual stationary ten-component endpoint matrices. The arbitrary
value outside the strict branch is never used in any theorem. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 600000
def tiltedMeasuredMatrix (d : NorthLengthVariation) (x y c : ℝ) (α : RegisteredOpenHinge→ℝ) : EndpointQuadratic := by
  classical
  exact if G : ClosedBranchAt d ∧ ExteriorBranchAt d then
    wardMeasuredEndpointQuadratic (actualHeightHessian c α d) x y (actual_height_hessian_swap c α d G.1 G.2)
  else wardMeasuredEndpointQuadratic 0 x y (by intro r s;rfl)

theorem measured_matrix_read {d : NorthLengthVariation} (C : ClosedBranchAt d) (B : ExteriorBranchAt d)
    (x y c : ℝ) (α : RegisteredOpenHinge→ℝ) :
    tiltedMeasuredMatrix d x y c α=wardMeasuredEndpointQuadratic (actualHeightHessian c α d) x y
      (actual_height_hessian_swap c α d C B) := by
  unfold tiltedMeasuredMatrix;rw [dif_pos (And.intro C B)]

theorem ten_slot_native_split {x m y a b f c : ℝ} {u v w : CutCoordinates}
    (X : x≠0) (M : m≠0) (Y : y≠0) (K : u 4=v 4) (T : v 4=w 4)
    (α β : RegisteredOpenHinge→ℝ)
    (Dreg : TiltRegular ⟨x,m,a,b,v 4,wardTip u,wardTip v⟩)
    (Ereg : TiltRegular ⟨m,y,b,f,v 4,wardTip v,wardTip w⟩)
    (N₁ : actualHeightHessian c α (lateralRegistration x m a b) northPoleImpulse northPoleImpulse≠0)
    (N₂ : actualHeightHessian c β (lateralRegistration m y b f) northPoleImpulse northPoleImpulse≠0)
    (G : let D : TiltStep:=⟨x,m,a,b,v 4,wardTip u,wardTip v⟩;let E : TiltStep:=⟨m,y,b,f,v 4,wardTip v,wardTip w⟩
      ∀ p q : NorthLengthVariation,oppositeCapFixedProbe true p→ oppositeCapFixedProbe false q→
      (∀ i,northLengthChange p .new (.shell i)=northLengthChange q .old (.shell i))→
      actualHeightHessian c α D.table D.variation p+actualHeightHessian c β E.table E.variation q=0) :
    middleStationary (tiltedMeasuredMatrix (lateralRegistration x m a b) x m c α)
      (tiltedMeasuredMatrix (lateralRegistration m y b f) m y c β) u v w := by
  let D : TiltStep:=⟨x,m,a,b,v 4,wardTip u,wardTip v⟩
  let E : TiltStep:=⟨m,y,b,f,v 4,wardTip v,wardTip w⟩
  let H₁:=actualHeightHessian c α D.table
  let H₂:=actualHeightHessian c β E.table
  have PL : H₁ D.variation northPoleImpulse=0 :=
    D.actual_anchored_pole_hessian_flat_zero Dreg.closed Dreg.exterior Dreg.flat Dreg.polar Dreg.equator c α
  have PR : H₂ E.variation northPoleImpulse=0 :=
    E.actual_anchored_pole_hessian_flat_zero Ereg.closed Ereg.exterior Ereg.flat Ereg.polar Ereg.equator c β
  have Ls : D.variation=wardEnd false x u+wardEnd true m v+D.variation 0•northPoleImpulse :=
    tilted_variation_end_split x m a b X M u v (v 4) K rfl
  have Rs : E.variation=wardEnd false m v+wardEnd true y w+E.variation 0•northPoleImpulse :=
    tilted_variation_end_split m y b f M Y v w (v 4) rfl T.symm
  change middleStationary (tiltedMeasuredMatrix D.table x m c α) (tiltedMeasuredMatrix E.table m y c β) _ _ _
  rw [measured_matrix_read Dreg.closed Dreg.exterior,measured_matrix_read Ereg.closed Ereg.exterior]
  unfold middleStationary;funext i
  let p:=wardEnd true m (coordinateImpulse i);let q:=wardEnd false m (coordinateImpulse i)
  have LP : oppositeCapFixedProbe true p := by intro j;exact wardEnd_old_read true m _ j
  have RP : oppositeCapFixedProbe false q := by intro j;exact wardEnd_new_read false m _ j
  have J : H₁ D.variation p+H₂ E.variation q=0 := G p q LP RP (wardEnd_same_inserted_legs m (coordinateImpulse i))
  change rightGradient _ u v i+leftGradient _ v w i=0
  rw [actual_ward_right_gradient_readback,actual_ward_left_gradient_readback]
  have HL : wardSchurPair H₁ (wardEnd false x u+wardEnd true m v) p=H₁ D.variation p := by
    have h:=PL;rw [Ls] at h
    rw [ward_schur_lift_of_stationary H₁ _ p (D.variation 0) N₁ h]
    conv_rhs=>rw [Ls]
  have HR : wardSchurPair H₂ (wardEnd false m v+wardEnd true y w) q=H₂ E.variation q := by
    have h:=PR;rw [Rs] at h
    rw [ward_schur_lift_of_stationary H₂ _ q (E.variation 0) N₂ h]
    conv_rhs=>rw [Rs]
  change wardSchurPair H₁ _ p+wardSchurPair H₂ _ q=0
  rw [HL,HR];exact J

#print axioms measured_matrix_read
#print axioms ten_slot_native_split
end
end SAQG.Causal.FacetTransport
