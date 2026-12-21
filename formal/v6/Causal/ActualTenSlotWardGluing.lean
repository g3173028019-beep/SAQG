import Causal.ActualMiddleActionWard
import Causal.ActualWardSchurMatrix

/-! The measured stationary quadratic steps satisfy the ten-slot Ward
identity under the proved shared flat test. The axis/physical block
split now follows from the two varying neighbors by QuadraticGluing. -/
namespace SAQG.Causal.FacetTransport
noncomputable section
set_option maxHeartbeats 500000

def actualWardStepMatrix (x y c : ℝ) (X : 1≤x) (W : x<y) (Y : y≤3)
    (a : RegisteredOpenHinge→ℝ) : EndpointQuadratic :=
  wardMeasuredEndpointQuadratic (actualHeightHessian c a (heightRegistration x y)) x y
    (actual_height_hessian_swap c a (heightRegistration x y)
      (actual_all_height_closed_branch W) (actual_all_height_exterior_branch X W Y))

private theorem actual_ward_pole_hessian_nonzero {x y c : ℝ} (X : 1≤x) (W : x<y) (Y : y≤3)
    (hc : 0<c) (a : RegisteredOpenHinge→ℝ) :
    actualHeightHessian c a (heightRegistration x y) northPoleImpulse northPoleImpulse≠0 := by
  have C := actual_all_height_closed_branch W
  have B := actual_all_height_exterior_branch X W Y
  have h0 : actualHeightControl false 0=northPoleImpulse := chron_control_zero (heightMarkSpan false)
  have P : actualHeightHessian c a (heightRegistration x y) (actualHeightControl false 0) northPoleImpulse =
      actualAllHeightPoleRow x y c 0 := by
    rw [actual_height_hessian_reads_directional c a _ C B]
    exact exact_actual_all_height_pole_rows W B false c a 0
  rw [h0] at P
  rw [P]
  exact (actual_all_height_pole_negative x y c ((by norm_num : (0:ℝ)<1).trans_le X) W hc).ne

theorem actual_ward_step_middle_stationary {x m y c : ℝ} (X : 1≤x) (W : x<m) (V : m<y) (Y : y≤3)
    (hc : 0<c) (α β : RegisteredOpenHinge→ℝ)
    (A : ∀ e, α (.new e)+β (.old e)=0)
    (u v w : CutCoordinates) (L : u 4=v 4) (R : v 4=w 4) :
    middleStationary (actualWardStepMatrix x m c X W (V.le.trans Y) α)
      (actualWardStepMatrix m y c (X.trans W.le) V Y β) u v w := by
  let D : ActualFlatClosedStep := ⟨x,m,v 4,wardTip u,wardTip v⟩
  let E : ActualFlatClosedStep := ⟨m,y,v 4,wardTip v,wardTip w⟩
  let DL := actualFlatMiddleVariation x m (v 4) (wardTip u) (wardTip v)
  let DR := actualFlatMiddleVariation m y (v 4) (wardTip v) (wardTip w)
  let H₁ := actualHeightHessian c α (heightRegistration x m)
  let H₂ := actualHeightHessian c β (heightRegistration m y)
  have N₁ : H₁ northPoleImpulse northPoleImpulse≠0 :=
    actual_ward_pole_hessian_nonzero X W (V.le.trans Y) hc α
  have N₂ : H₂ northPoleImpulse northPoleImpulse≠0 :=
    actual_ward_pole_hessian_nonzero (X.trans W.le) V Y hc β
  have PL : H₁ DL northPoleImpulse=0 :=
    D.actual_anchored_pole_hessian_flat_zero X W (V.le.trans Y) c α
  have PR : H₂ DR northPoleImpulse=0 :=
    E.actual_anchored_pole_hessian_flat_zero (X.trans W.le) V Y c β
  have Ls : DL=wardEnd false x u+wardEnd true m v+DL 0•northPoleImpulse :=
    actual_flat_middle_variation_end_split x m u v (v 4) L rfl
  have Rs : DR=wardEnd false m v+wardEnd true y w+DR 0•northPoleImpulse :=
    actual_flat_middle_variation_end_split m y v w (v 4) rfl R.symm
  unfold middleStationary
  funext i
  let p := wardEnd true m (coordinateImpulse i)
  let q := wardEnd false m (coordinateImpulse i)
  have LP : oppositeCapFixedProbe true p := by intro j; exact wardEnd_old_read true m _ j
  have RP : oppositeCapFixedProbe false q := by intro j; exact wardEnd_new_read false m _ j
  have KP : ∀ j, northLengthChange p .new (.shell j)=northLengthChange q .old (.shell j) :=
    wardEnd_same_inserted_legs m (coordinateImpulse i)
  have J : H₁ DL p+H₂ DR q=0 :=
    actual_middle_glued_hessian_is_stationary X W V Y (v 4) c (wardTip u) (wardTip v) (wardTip w)
      α β A p q LP RP KP
  change rightGradient (actualWardStepMatrix x m c X W (V.le.trans Y) α) u v i +
    leftGradient (actualWardStepMatrix m y c (X.trans W.le) V Y β) v w i =0
  unfold actualWardStepMatrix
  rw [actual_ward_right_gradient_readback,actual_ward_left_gradient_readback]
  have HL : wardSchurPair H₁ (wardEnd false x u+wardEnd true m v) p=H₁ DL p := by
    have E' := PL
    rw [Ls] at E'
    rw [ward_schur_lift_of_stationary H₁ _ p (DL 0) N₁ E']
    conv_rhs => rw [Ls]
  have HR : wardSchurPair H₂ (wardEnd false m v+wardEnd true y w) q=H₂ DR q := by
    have E' := PR
    rw [Rs] at E'
    rw [ward_schur_lift_of_stationary H₂ _ q (DR 0) N₂ E']
    conv_rhs => rw [Rs]
  change wardSchurPair H₁ (wardEnd false x u+wardEnd true m v) p+
    wardSchurPair H₂ (wardEnd false m v+wardEnd true y w) q=0
  rw [HL,HR]
  exact J

theorem actual_ward_mixed_block_physical_only {r x y s c : ℝ}
    (R : 1≤r) (RX : r<x) (XY : x<y) (YS : y<s) (S : s≤3) (hc : 0<c)
    (α β γ : RegisteredOpenHinge→ℝ)
    (Xmatch : ∀ e, α (.new e)+β (.old e)=0)
    (Ymatch : ∀ e, β (.new e)+γ (.old e)=0) :
    let M := actualWardStepMatrix x y c (R.trans RX.le) XY (YS.le.trans S) β
    ∀ i j, M.mixed i j=if i=4 ∧ j=4 then M.mixed 4 4 else 0 := by
  let P := actualWardStepMatrix r x c R RX (XY.le.trans (YS.le.trans S)) α
  let M := actualWardStepMatrix x y c (R.trans RX.le) XY (YS.le.trans S) β
  let N := actualWardStepMatrix y s c (R.trans (RX.le.trans XY.le)) YS S γ
  have before : ∀ a b d : CutCoordinates, a 4=b 4 → b 4=d 4 → middleStationary P M a b d :=
    actual_ward_step_middle_stationary R RX XY (YS.le.trans S) hc α β Xmatch
  have after : ∀ a b d : CutCoordinates, a 4=b 4 → b 4=d 4 → middleStationary M N a b d :=
    actual_ward_step_middle_stationary (R.trans RX.le) XY YS S hc β γ Ymatch
  exact mixed_is_physical_only P M N before after

theorem actual_ward_matched_endpoint_phases_cancel {r x m y s c : ℝ}
    (R : 1≤r) (RX : r<x) (XM : x<m) (MY : m<y) (YS : y<s) (S : s≤3) (hc : 0<c)
    (α β γ δ : RegisteredOpenHinge→ℝ)
    (AX : ∀ e, α (.new e)+β (.old e)=0)
    (AM : ∀ e, β (.new e)+γ (.old e)=0)
    (AY : ∀ e, γ (.new e)+δ (.old e)=0) (q : CutCoordinates) :
    let M := actualWardStepMatrix x m c (R.trans RX.le) XM (MY.le.trans (YS.le.trans S)) β
    let N := actualWardStepMatrix m y c (R.trans (RX.le.trans XM.le)) MY (YS.le.trans S) γ
    outgoingPhase M q+incomingPhase N q=0 := by
  let M := actualWardStepMatrix x m c (R.trans RX.le) XM (MY.le.trans (YS.le.trans S)) β
  let N := actualWardStepMatrix m y c (R.trans (RX.le.trans XM.le)) MY (YS.le.trans S) γ
  have LM : ∀ i j, M.mixed i j=if i=4 ∧ j=4 then M.mixed 4 4 else 0 :=
    actual_ward_mixed_block_physical_only R RX XM MY (YS.le.trans S) hc α β γ AX AM
  have RN : ∀ i j, N.mixed i j=if i=4 ∧ j=4 then N.mixed 4 4 else 0 :=
    actual_ward_mixed_block_physical_only (R.trans RX.le) XM MY YS S hc β γ δ AM AY
  have H : middleStationary M N q q q :=
    actual_ward_step_middle_stationary (R.trans RX.le) XM MY (YS.le.trans S) hc β γ AM q q q rfl rfl
  exact phase_cancels_at_insertion M N q LM RN H

#print axioms actual_ward_step_middle_stationary
#print axioms actual_ward_mixed_block_physical_only
#print axioms actual_ward_matched_endpoint_phases_cancel
end
end SAQG.Causal.FacetTransport
