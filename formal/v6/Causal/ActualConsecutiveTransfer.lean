import Causal.SecondChronologicalDiagonal

/-! Source wedge:step, wedge:kernel, wedge:cut for the independently
checked consecutive 1→2 and 2→3 moves. On their literal shared p=2 cut
both use the same perturbed V section and canonical Q. Fixed anchor
conventions need not agree: the cut exchange is derived explicitly. -/
namespace SAQG.Causal.FacetTransport
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

def secondSourceStep (c : ℝ) (hc : 0<c) : StepGeometry ℝ where
  x := 2
  y := 3
  x_pos := by norm_num
  ordered := by norm_num
  __ := sourceReferenceStep c hc

def secondSourceLRat : ℚ := sourceReferenceEquatorRat+6*sourceReferenceARat
def secondSourceHRat : ℚ := 2*sourceReferenceEquatorRat+sourceReferencePolesRat+18*sourceReferenceARat

theorem exact_second_source_coefficient :
    -(chronologicalPoleCoefficient .second 1*chronologicalPoleCoefficient .second 2)/
        chronologicalPoleCoefficient .second 0 = -9*secondSourceLRat^2/(16*secondSourceHRat) := by
  decide +kernel

private theorem second_source_a (c : ℝ) (hc : 0<c) :
    (secondSourceStep c hc).a=(sourceReferenceARat:ℝ) :=
  actual_source_reference_a c hc

private theorem second_source_l (c : ℝ) (hc : 0<c) :
    (secondSourceStep c hc).L=(secondSourceLRat:ℝ) := by
  unfold StepGeometry.L
  rw [second_source_a]
  change (sourceReferenceEquatorRat:ℝ)+(sourceReferenceARat:ℝ)*2*3=(secondSourceLRat:ℝ)
  unfold secondSourceLRat
  push_cast
  ring

private theorem second_source_h (c : ℝ) (hc : 0<c) :
    (secondSourceStep c hc).H=(secondSourceHRat:ℝ) := by
  unfold StepGeometry.H
  rw [second_source_a]
  change 2*(sourceReferenceEquatorRat:ℝ)+(sourceReferencePolesRat:ℝ)+3*(sourceReferenceARat:ℝ)*2*3 =
    (secondSourceHRat:ℝ)
  unfold secondSourceHRat
  push_cast
  ring

private theorem second_source_volume_times_d (c : ℝ) (hc : 0<c) :
    (secondSourceStep c hc).volume*(secondSourceStep c hc).D=√(chronVolumeSqRat .second:ℝ) := by
  have D : (secondSourceStep c hc).D=(sourceReferenceStep c hc).D := by
    change √(sourceReferenceARat:ℝ)*((3:ℝ)-2)=√(sourceReferenceARat:ℝ)*((2:ℝ)-1)
    ring
  rw [D]
  change (sourceReferenceStep c hc).volume*(sourceReferenceStep c hc).D=_
  rw [actual_source_reference_volume_times_d]
  congr 1
  norm_num [chronVolumeSqRat,chronNew,chronOld,referenceCellVolumeSquare]

theorem exact_actual_second_source_mixed (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c a (z,ψ z)=0) :
    secondReducedUVMixed c a ψ=(secondSourceStep c hc).mixed := by
  rw [second_stationary_reduced_uv_mixed c a hc ψ Z C S,StepGeometry.schur_mixed_formula]
  unfold StepGeometry.mixedClosed
  rw [second_source_l,second_source_h]
  let d : ℝ := √(chronVolumeSqRat .second:ℝ)
  have E : 16*(secondSourceStep c hc).volume*(secondSourceStep c hc).D = 16*d := by
    rw [mul_assoc,second_source_volume_times_d]
  rw [E]
  let r := c/d
  have P (j : Fin 3) : secondPoleRow c j=r*(chronologicalPoleCoefficient .second j:ℝ) := by
    unfold secondPoleRow actualChronologicalPoleRow r d
    ring
  rw [P,P,P]
  have hD : d≠0 := Real.sqrt_ne_zero'.2 (by norm_num [chronVolumeSqRat,chronOld,chronNew])
  have hK : (chronologicalPoleCoefficient .second 0:ℝ)≠0 := by norm_num [chronologicalPoleCoefficient]
  have hR : r≠0 := div_ne_zero hc.ne' hD
  have hH : (secondSourceHRat:ℝ)≠0 := by
    exact_mod_cast (show secondSourceHRat≠0 by decide +kernel)
  have T := congrArg (fun q : ℚ => (q:ℝ)) exact_second_source_coefficient
  push_cast at T
  have F : -(r*(chronologicalPoleCoefficient .second 1:ℝ)*(r*(chronologicalPoleCoefficient .second 2:ℝ)))/
      (r*(chronologicalPoleCoefficient .second 0:ℝ)) =
      r*(-((chronologicalPoleCoefficient .second 1:ℝ)*(chronologicalPoleCoefficient .second 2:ℝ))/
        (chronologicalPoleCoefficient .second 0:ℝ)) := by field_simp [hR,hK]
  rw [F,T]
  change c/d*(-9*(secondSourceLRat:ℝ)^2/(16*(secondSourceHRat:ℝ))) =
    -(9*c*(secondSourceLRat:ℝ)^2)/(16*d*(secondSourceHRat:ℝ))
  field_simp [hD,hH]

def secondPhysicalQuadratic (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ)
    (qx qy : ℝ) : ℝ :=
  secondReducedSecond c a ψ (secondPhysicalUV (qx,qy)) (secondPhysicalUV (qx,qy))/2
def secondEntrancePhase (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) (ψ : UVEndpoint→ℝ)
    (q : ℝ) : ℝ :=
  (1/(secondSourceStep c hc).tau-4*secondReducedSecond c a ψ oldUVImpulse oldUVImpulse)*q^2/2
def secondExitPhase (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) (ψ : UVEndpoint→ℝ)
    (q : ℝ) : ℝ :=
  (9*secondReducedSecond c a ψ newUVImpulse newUVImpulse-1/(secondSourceStep c hc).tau)*q^2/2

private theorem second_inverse_time (c : ℝ) (hc : 0<c) :
    1/(secondSourceStep c hc).tau=-6*(secondSourceStep c hc).mixed := by
  let W := secondSourceStep c hc
  change (1:ℝ)/(-(1:ℝ)/(2*3*W.mixed))=-6*W.mixed
  field_simp [W.mixed_neg.ne]
  norm_num

theorem actual_second_physical_quadratic_phases (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (D : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c a (z,ψ z)=0) (qx qy : ℝ) :
    secondPhysicalQuadratic c a ψ qx qy=secondExitPhase c a hc ψ qy-secondEntrancePhase c a hc ψ qx+
      (qy-qx)^2/(2*(secondSourceStep c hc).tau) := by
  let H := secondReducedSecond c a ψ
  let W := secondSourceStep c hc
  have E : secondPhysicalUV (qx,qy)=(2*qx)•oldUVImpulse+(3*qy)•newUVImpulse := by
    ext <;> simp [secondPhysicalUV,oldUVImpulse,newUVImpulse]
  have M : H newUVImpulse oldUVImpulse=W.mixed :=
    (second_mixed_is_reduced_second c a ψ Z D S).symm.trans
      (exact_actual_second_source_mixed c a hc ψ Z D S)
  have N : H oldUVImpulse newUVImpulse=W.mixed :=
    (exact_second_reduced_second_symmetric c a hc ψ Z D S _ _).trans M
  have I : (1:ℝ)/W.tau=-6*W.mixed := second_inverse_time c hc
  unfold secondPhysicalQuadratic secondExitPhase secondEntrancePhase
  rw [E]
  change H ((2*qx)•oldUVImpulse+(3*qy)•newUVImpulse) ((2*qx)•oldUVImpulse+(3*qy)•newUVImpulse)/2 =
    (9*H newUVImpulse newUVImpulse-1/W.tau)*qy^2/2-
    (1/W.tau-4*H oldUVImpulse oldUVImpulse)*qx^2/2+(qy-qx)^2/(2*W.tau)
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,M,N,I]
  have R : (qy-qx)^2/(2*W.tau)=(1/W.tau)*(qy-qx)^2/2 := by
    rw [div_mul_eq_div_div_swap]
    ring
  rw [R,I]
  ring

def actualSecondDressedUnitary (ħ c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) : Wave ≃ₗᵢ[ℂ] Wave :=
  (boundaryPhaseUnitary ħ (-secondEntrancePhase c a hc ψ) (by unfold secondEntrancePhase; fun_prop)).trans
    ((reducedUnitary ħ (secondSourceStep c hc).tau).trans
      (boundaryPhaseUnitary ħ (secondExitPhase c a hc ψ) (by unfold secondExitPhase; fun_prop)))

def actualInsertedCutExchange (ħ c : ℝ) (a b : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ₁ ψ₂ : UVEndpoint→ℝ) : Wave ≃ₗᵢ[ℂ] Wave :=
  boundaryPhaseUnitary ħ (secondEntrancePhase c b hc ψ₂-actualExitPhase c a hc ψ₁)
    (by unfold secondEntrancePhase actualExitPhase; fun_prop)

/-- The actual source-ordered transfers compose on their identical Q
section, with the explicit phase convention change and no assertion
that the two independent middle phase readings agree by themselves. -/
theorem actual_consecutive_dressed_composition (ħ c : ℝ) (a b : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ₁ ψ₂ : UVEndpoint→ℝ) (f : Wave) :
    actualSecondDressedUnitary ħ c b hc ψ₂
      (actualInsertedCutExchange ħ c a b hc ψ₁ ψ₂ (actualRefDressedUnitary ħ c a hc ψ₁ f)) =
    boundaryPhaseUnitary ħ (secondExitPhase c b hc ψ₂) (by unfold secondExitPhase; fun_prop)
      (reducedUnitary ħ ((secondSourceStep c hc).tau+(sourceReferenceStep c hc).tau)
        (boundaryPhaseUnitary ħ (-actualEntrancePhase c a hc ψ₁)
          (by unfold actualEntrancePhase; fun_prop) f)) := by
  let A := actualExitPhase c a hc ψ₁
  let B := secondEntrancePhase c b hc ψ₂
  let X := actualEntrancePhase c a hc ψ₁
  let Y := secondExitPhase c b hc ψ₂
  let t := (sourceReferenceStep c hc).tau
  let u := (secondSourceStep c hc).tau
  have ca : Continuous A := by unfold A actualExitPhase; fun_prop
  have cb : Continuous B := by unfold B secondEntrancePhase; fun_prop
  have cx : Continuous X := by unfold X actualEntrancePhase; fun_prop
  have cy : Continuous Y := by unfold Y secondExitPhase; fun_prop
  let F := reducedUnitary ħ t (boundaryPhaseLp ħ (-X) cx.neg f)
  change boundaryPhaseLp ħ Y cy (reducedUnitary ħ u (boundaryPhaseLp ħ (-B) cb.neg
    (boundaryPhaseLp ħ (B-A) (cb.sub ca) (boundaryPhaseLp ħ A ca F)))) =
    boundaryPhaseLp ħ Y cy (reducedUnitary ħ (u+t) (boundaryPhaseLp ħ (-X) cx.neg f))
  rw [measured_boundary_phase_lp_add ħ (B-A) A (cb.sub ca) ca]
  have Z : B-A+A=B := sub_add_cancel B A
  simp only [Z]
  have J : boundaryPhaseLp ħ (-B) cb.neg (boundaryPhaseLp ħ B cb F)=F :=
    (boundaryPhaseUnitary ħ B cb).symm_apply_apply F
  rw [J]
  unfold F
  rw [reducedUnitary_semigroup]

theorem exists_actual_consecutive_stationary_transfers (c : ℝ) (a b : RegisteredOpenHinge→ℝ) (hc : 0<c) :
    ∃ ψ₁ ψ₂ : UVEndpoint→ℝ, ψ₁ 0=0 ∧ ψ₂ 0=0 ∧ ContDiffAt ℝ 1 ψ₁ 0 ∧ ContDiffAt ℝ 1 ψ₂ 0 ∧
      (∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ₁ z)=0) ∧
      (∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c b (z,ψ₂ z)=0) ∧
      ∀ x m y : ℝ, ∀ i : Link,
        referenceVaried (chronReference .first+actualLengthSlice (actualPhysicalUV (x,m),ψ₁ (actualPhysicalUV (x,m))))
            .new (.shell i) =
        referenceVaried (secondChronologicalBase+
          secondChronologicalLinearSlice (secondPhysicalUV (m,y),ψ₂ (secondPhysicalUV (m,y)))) .old (.shell i) := by
  obtain ⟨ψ₁,Z₁,D₁,S₁,_⟩ := actual_stationary_pole_section c a hc
  obtain ⟨ψ₂,Z₂,D₂,S₂,_⟩ := second_stationary_pole_section c b hc
  exact ⟨ψ₁,ψ₂,Z₁,Z₂,D₁,D₂,S₁,S₂,fun x m y i =>
    actual_common_cut_has_same_full_leg_lengths x m y _ _ i⟩

#print axioms exact_actual_second_source_mixed
#print axioms actual_second_physical_quadratic_phases
#print axioms actual_consecutive_dressed_composition
#print axioms exists_actual_consecutive_stationary_transfers
end
end SAQG.Causal.FacetTransport
