import Causal.ActualTenSlotWardGluing

/-! The measured ten-slot action's surviving mixed coefficient, read
through the source's opposite-port section. This identifies the
physical interval without identifying the two section representatives
as lengths or choosing the same section on both exterior cuts. -/
namespace SAQG.Causal.FacetTransport
open Matrix ContinuousLinearMap
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000

def wardVSection (p : ℝ) : CutCoordinates := ![0,0,0,p/2,1]

theorem ward_v_section_same_Q (p : ℝ) : wardVSection p 4=(1:ℝ) := rfl

theorem ward_leg_physical_Q {p : ℝ} (hp : p≠0) (z : CutCoordinates) :
    physicalQ p (wardLeg p z)=z 4 := by
  simp [physicalQ,wardLeg,gaugeInvariant,poleSum,equatorSum,tipDifferential]
  field_simp [hp]
  ring


private theorem ward_read_entrance_U (x : ℝ) :
    wardEnd false x (coordinateImpulse 4)=x•actualHeightControl false 1 := by
  ext i
  fin_cases i <;>
    norm_num [wardEnd,wardEndData,wardLeg,tipDifferential,cutTipCovector,wardTip,
      coordinateImpulse,Fin.castSucc,chronControl,chronControlSlot,heightMarkSpan,
      chronologicalOldPole,oldLengthSlot]

private theorem ward_read_exit_V (y : ℝ) :
    wardEnd true y (wardVSection y)=y•actualHeightControl false 2 := by
  ext i
  fin_cases i <;>
    norm_num [wardEnd,wardEndData,wardLeg,tipDifferential,cutTipCovector,wardTip,
      wardVSection,Fin.castSucc,chronControl,chronControlSlot,heightMarkSpan,
      chronologicalNewPole,newLengthSlot] <;> ring

private theorem physical_matrix_mulVec_first (M : EndpointQuadratic)
    (R : ∀ i j, M.mixed i j=if i=4 ∧ j=4 then M.mixed 4 4 else 0)
    (z : CutCoordinates) :
    (leftGradient M 0 z) 4=M.mixed 4 4*z 4 := by
  classical
  have h (i : Fin 5) : M.mixed 4 i=if i=4 then M.mixed 4 4 else 0 := by
    simpa only [true_and] using R 4 i
  simp only [leftGradient,Pi.add_apply,Matrix.mulVec_zero,Pi.zero_apply,zero_add]
  change (∑ i : Fin 5, M.mixed 4 i*z i)=_
  calc
    _ = ∑ i : Fin 5, if i=4 then M.mixed 4 4*z 4 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases e : i=4
      · subst i
        simp
      · rw [h i]
        simp only [ite_eq_right e,zero_mul]
    _ = _ := by simp

theorem actual_ward_QQ_is_source_mixed {r x y s c : ℝ}
    (R : 1≤r) (RX : r<x) (XY : x<y) (YS : y<s) (S : s≤3) (hc : 0<c)
    (α β γ : RegisteredOpenHinge→ℝ)
    (Xmatch : ∀ e, α (.new e)+β (.old e)=0)
    (Ymatch : ∀ e, β (.new e)+γ (.old e)=0) :
    let hx : 0<x := (by norm_num : (0:ℝ)<1).trans (R.trans_lt RX)
    let M := actualWardStepMatrix x y c (R.trans RX.le) XY (YS.le.trans S) β
    M.mixed 4 4=x*y*(actualFiniteHeightStep x y c hx XY hc).mixed := by
  let hx : 0<x := (by norm_num : (0:ℝ)<1).trans (R.trans_lt RX)
  let M := actualWardStepMatrix x y c (R.trans RX.le) XY (YS.le.trans S) β
  let H := actualHeightHessian c β (heightRegistration x y)
  let B := actual_all_height_exterior_branch (R.trans RX.le) XY (YS.le.trans S)
  let C := actual_all_height_closed_branch XY
  let SY := actual_height_hessian_swap c β (heightRegistration x y) C B
  let i := actualHeightControl false 1
  let j := actualHeightControl false 2
  let u := northPoleImpulse
  have rank := actual_ward_mixed_block_physical_only R RX XY YS S hc α β γ Xmatch Ymatch
  have A₀ : (leftGradient M 0 (wardVSection y)) 4=M.mixed 4 4 :=
    (physical_matrix_mulVec_first M rank (wardVSection y)).trans (mul_one _)
  have A₁ := actual_ward_left_gradient_readback H x y SY 0 (wardVSection y) 4
  change (leftGradient M 0 (wardVSection y)) 4=
    wardSchurPair H (wardEnd false x 0+wardEnd true y (wardVSection y))
      (wardEnd false x (coordinateImpulse 4)) at A₁
  rw [A₀,map_zero,zero_add,ward_read_entrance_U,ward_read_exit_V,
    ward_schur_pair_symm H SY] at A₁
  have Z : H j i=0 := by
    change actualHeightHessian c β (heightRegistration x y) j i=0
    rw [actual_height_hessian_reads_directional c β _ C B]
    exact exact_actual_direct_raw_mixed_zero (heightRegistration x y) C B c β
  have P (k : Fin 3) : H (actualHeightControl false k) u=actualAllHeightPoleRow x y c k := by
    change actualHeightHessian c β (heightRegistration x y) _ _=_
    rw [actual_height_hessian_reads_directional c β _ C B]
    exact exact_actual_all_height_pole_rows XY B false c β k
  have U : actualHeightControl false 0=u := chron_control_zero (heightMarkSpan false)
  have PA : H u u=actualAllHeightPoleRow x y c 0 :=
    (congrArg (fun v : NorthLengthVariation => H v u) U.symm).trans (P 0)
  have P₁ : H i u=actualAllHeightPoleRow x y c 1 := P 1
  have P₂ : H u j=actualAllHeightPoleRow x y c 2 := (SY u j).trans (P 2)
  have ZZ : H i j=0 := (SY i j).trans Z
  change M.mixed 4 4=x*y*(actualFiniteHeightStep x y c hx XY hc).mixed
  rw [A₁,wardSchurPair]
  change H (x•i) (y•j)-H (x•i) u*H u (y•j)/H u u=_
  simp only [map_smul,smul_apply,smul_eq_mul,ZZ,P₁,P₂,PA,mul_zero,zero_sub]
  rw [← exact_actual_height_schur_to_source x y c hx XY hc]
  ring

theorem actual_ward_arbitrary_anchor_mixed_block {x y c : ℝ}
    (X : 1<x) (XY : x<y) (Y : y<3) (hc : 0<c)
    (a : RegisteredOpenHinge→ℝ) :
    let M := actualWardStepMatrix x y c X.le XY Y.le a
    ∀ i j, M.mixed i j=if i=4 ∧ j=4 then M.mixed 4 4 else 0 := by
  let α : RegisteredOpenHinge→ℝ := fun
    | .new e => -a (.old e)
    | _ => 0
  let γ : RegisteredOpenHinge→ℝ := fun
    | .old e => -a (.new e)
    | _ => 0
  exact actual_ward_mixed_block_physical_only le_rfl X XY Y le_rfl hc α a γ
    (fun e => neg_add_cancel (a (.old e))) (fun e => add_neg_cancel (a (.new e)))

theorem actual_ward_step_source_endpoint_split {r x y s c : ℝ}
    (R : 1≤r) (RX : r<x) (XY : x<y) (YS : y<s) (S : s≤3) (hc : 0<c)
    (α β γ : RegisteredOpenHinge→ℝ)
    (Xmatch : ∀ e, α (.new e)+β (.old e)=0)
    (Ymatch : ∀ e, β (.new e)+γ (.old e)=0) (a b : CutCoordinates) :
    let hx : 0<x := (by norm_num : (0:ℝ)<1).trans (R.trans_lt RX)
    let M := actualWardStepMatrix x y c (R.trans RX.le) XY (YS.le.trans S) β
    stepQuadratic M a b=incomingPhase M a+outgoingPhase M b+
      (b 4-a 4)^2/(2*(actualFiniteHeightStep x y c hx XY hc).tau) := by
  let hx : 0<x := (by norm_num : (0:ℝ)<1).trans (R.trans_lt RX)
  let U := actualFiniteHeightStep x y c hx XY hc
  let M := actualWardStepMatrix x y c (R.trans RX.le) XY (YS.le.trans S) β
  have rk := actual_ward_mixed_block_physical_only R RX XY YS S hc α β γ Xmatch Ymatch
  have K := actual_ward_QQ_is_source_mixed R RX XY YS S hc α β γ Xmatch Ymatch
  have E : 1/U.tau= -x*y*U.mixed := by
    change 1/(-(1:ℝ)/(x*y*U.mixed))=_
    field_simp [hx.ne',(hx.trans XY).ne',U.mixed_neg.ne]
  change stepQuadratic M a b=incomingPhase M a+outgoingPhase M b+(b 4-a 4)^2/(2*U.tau)
  have F : (b 4-a 4)^2/(2*U.tau)=(b 4-a 4)^2*(1/U.tau)/2 := by ring
  rw [separates_into_endpoint_phases M a b rk,K,F,E]
  ring

#print axioms ward_leg_physical_Q
#print axioms actual_ward_QQ_is_source_mixed
#print axioms actual_ward_arbitrary_anchor_mixed_block
#print axioms actual_ward_step_source_endpoint_split
end
end SAQG.Causal.FacetTransport
