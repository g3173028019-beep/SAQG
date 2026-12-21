import Causal.Section12IndependentPhases
/-! Opposite physical ports read the true Schur coefficient of the same
quadratic action once the genuine Ward theorem removes gauge-containing mixed entries. -/
namespace SAQG.Causal.FacetTransport
open Filter Matrix ContinuousLinearMap
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 520000
private theorem tilted_entrance_U (x : ℝ) :
    wardEnd false x (coordinateImpulse 4)=x•actualHeightControl false 1 := by
  ext i
  fin_cases i <;>
    norm_num [wardEnd,wardEndData,wardLeg,tipDifferential,cutTipCovector,wardTip,
      coordinateImpulse,Fin.castSucc,chronControl,chronControlSlot,heightMarkSpan,
      chronologicalOldPole,oldLengthSlot]

private theorem tilted_exit_V (y : ℝ) :
    wardEnd true y (wardVSection y)=y•actualHeightControl false 2 := by
  ext i
  fin_cases i <;>
    norm_num [wardEnd,wardEndData,wardLeg,tipDifferential,cutTipCovector,wardTip,
      wardVSection,Fin.castSucc,chronControl,chronControlSlot,heightMarkSpan,
      chronologicalNewPole,newLengthSlot] <;> ring

private theorem tilted_matrix_physical_read (M : EndpointQuadratic)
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

theorem tilted_QQ_identified {x y z r c : ℝ} (β : RegisteredOpenHinge→ℝ)
    (C : ClosedBranchAt (lateralRegistration x y z r)) (B : ExteriorBranchAt (lateralRegistration x y z r))
    (rank : purelyPhysical (matrixAt x y z r c β)) :
    (matrixAt x y z r c β).mixed 4 4=x*y*srcTiltedMixed (lateralRegistration x y z r) c β := by
  let d:=lateralRegistration x y z r
  let M:=matrixAt x y z r c β
  let H:=actualHeightHessian c β d
  let SY:=actual_height_hessian_swap c β d C B
  let i:=chronControl .direct 1
  let j:=chronControl .direct 2
  let u:=northPoleImpulse
  have A₀ : (leftGradient M 0 (wardVSection y)) 4=M.mixed 4 4 :=
    (tilted_matrix_physical_read M rank (wardVSection y)).trans (mul_one _)
  have A₁ := actual_ward_left_gradient_readback H x y SY 0 (wardVSection y) 4
  rw [←measured_matrix_read C B x y c β] at A₁
  change (leftGradient M 0 (wardVSection y)) 4=
    wardSchurPair H (wardEnd false x 0+wardEnd true y (wardVSection y))
      (wardEnd false x (coordinateImpulse 4)) at A₁
  rw [A₀,map_zero,zero_add,tilted_entrance_U,tilted_exit_V,
    ward_schur_pair_symm H SY] at A₁
  have Z : H j i=0 := by
    change actualHeightHessian c β d j i=0
    rw [actual_height_hessian_reads_directional c β _ C B]
    exact exact_actual_direct_raw_mixed_zero d C B c β
  have P (k : Fin 3) : H (chronControl .direct k) u=srcPoleRow d c β k := by
    change actualHeightHessian c β d _ _=_
    rw [actual_height_hessian_reads_directional c β _ C B]
    rfl
  have U : chronControl .direct 0=u := chron_control_zero .direct
  have PA : H u u=srcPoleRow d c β 0 :=
    (congrArg (fun v : NorthLengthVariation => H v u) U.symm).trans (P 0)
  have P₁ : H i u=srcPoleRow d c β 1 := P 1
  have P₂ : H u j=srcPoleRow d c β 2 := (SY u j).trans (P 2)
  have ZZ : H i j=0 := (SY i j).trans Z
  change M.mixed 4 4=x*y*srcTiltedMixed d c β
  rw [A₁,wardSchurPair]
  change H (x•i) (y•j)-H (x•i) u*H u (y•j)/H u u=_
  simp only [map_smul,smul_apply,smul_eq_mul,ZZ,P₁,P₂,PA,mul_zero,zero_sub]
  unfold srcTiltedMixed
  ring

theorem source_lateral_phase_split {x y z r c : ℝ} (β : RegisteredOpenHinge→ℝ)
    (C : ClosedBranchAt (lateralRegistration x y z r)) (B : ExteriorBranchAt (lateralRegistration x y z r))
    (rank : purelyPhysical (matrixAt x y z r c β)) (u v : CutCoordinates) :
    let M:=matrixAt x y z r c β
    stepQuadratic M u v=incomingPhase M u+outgoingPhase M v-
      x*y*srcTiltedMixed (lateralRegistration x y z r) c β*(v 4-u 4)^2/2 := by
  dsimp only
  rw [separates_into_endpoint_phases _ _ _ rank,tilted_QQ_identified β C B rank]

#print axioms tilted_QQ_identified
#print axioms source_lateral_phase_split
end
end SAQG.Causal.FacetTransport
