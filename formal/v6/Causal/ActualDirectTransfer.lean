import Causal.DirectChronologicalDiagonal

/-! The genuine 1→3 source-comparator interval and dressed transfer
from its independently registered actual anchored action. -/
namespace SAQG.Causal.FacetTransport
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

def directSourceStep (c : ℝ) (hc : 0<c) : StepGeometry ℝ where
  x := 1
  y := 3
  x_pos := by norm_num
  ordered := by norm_num
  __ := sourceReferenceStep c hc

def directSourceLRat : ℚ := sourceReferenceEquatorRat+3*sourceReferenceARat
def directSourceHRat : ℚ := 2*sourceReferenceEquatorRat+sourceReferencePolesRat+9*sourceReferenceARat

theorem exact_direct_source_coefficient :
    -(chronologicalPoleCoefficient .direct 1*chronologicalPoleCoefficient .direct 2)/
        chronologicalPoleCoefficient .direct 0 = -9*directSourceLRat^2/(16*directSourceHRat) := by
  decide +kernel

private theorem direct_source_a (c : ℝ) (hc : 0<c) :
    (directSourceStep c hc).a=(sourceReferenceARat:ℝ) :=
  actual_source_reference_a c hc

private theorem direct_source_l (c : ℝ) (hc : 0<c) :
    (directSourceStep c hc).L=(directSourceLRat:ℝ) := by
  unfold StepGeometry.L
  rw [direct_source_a]
  change (sourceReferenceEquatorRat:ℝ)+(sourceReferenceARat:ℝ)*1*3=(directSourceLRat:ℝ)
  unfold directSourceLRat
  push_cast
  ring

private theorem direct_source_h (c : ℝ) (hc : 0<c) :
    (directSourceStep c hc).H=(directSourceHRat:ℝ) := by
  unfold StepGeometry.H
  rw [direct_source_a]
  change 2*(sourceReferenceEquatorRat:ℝ)+(sourceReferencePolesRat:ℝ)+3*(sourceReferenceARat:ℝ)*1*3 =
    (directSourceHRat:ℝ)
  unfold directSourceHRat
  push_cast
  ring

private theorem direct_source_volume_times_d (c : ℝ) (hc : 0<c) :
    (directSourceStep c hc).volume*(directSourceStep c hc).D=√(chronVolumeSqRat .direct:ℝ) := by
  have D : (directSourceStep c hc).D=2*(sourceReferenceStep c hc).D := by
    change √(sourceReferenceARat:ℝ)*((3:ℝ)-1)=2*(√(sourceReferenceARat:ℝ)*((2:ℝ)-1))
    ring
  rw [D]
  change (sourceReferenceStep c hc).volume*(2*(sourceReferenceStep c hc).D)=_
  rw [← mul_assoc, mul_comm ((sourceReferenceStep c hc).volume) 2,mul_assoc,
    actual_source_reference_volume_times_d]
  have E : (chronVolumeSqRat .direct:ℝ)=4*referenceCellVolumeSquare := by
    norm_num [chronVolumeSqRat,chronOld,chronNew,referenceCellVolumeSquare]
  rw [E,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show √(4:ℝ)=2 by norm_num]

theorem exact_actual_direct_source_mixed (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), directSlicePole c a (z,ψ z)=0) :
    directReducedUVMixed c a ψ=(directSourceStep c hc).mixed := by
  rw [direct_stationary_reduced_uv_mixed c a hc ψ Z C S,StepGeometry.schur_mixed_formula]
  unfold StepGeometry.mixedClosed
  rw [direct_source_l,direct_source_h]
  let d : ℝ := √(chronVolumeSqRat .direct:ℝ)
  have E : 16*(directSourceStep c hc).volume*(directSourceStep c hc).D = 16*d := by
    rw [mul_assoc,direct_source_volume_times_d]
  rw [E]
  let r := c/d
  have P (j : Fin 3) : directPoleRow c j=r*(chronologicalPoleCoefficient .direct j:ℝ) := by
    unfold directPoleRow actualChronologicalPoleRow r d
    ring
  rw [P,P,P]
  have hD : d≠0 := Real.sqrt_ne_zero'.2 (by norm_num [chronVolumeSqRat,chronOld,chronNew])
  have hK : (chronologicalPoleCoefficient .direct 0:ℝ)≠0 := by norm_num [chronologicalPoleCoefficient]
  have hR : r≠0 := div_ne_zero hc.ne' hD
  have hH : (directSourceHRat:ℝ)≠0 := by
    exact_mod_cast (show directSourceHRat≠0 by decide +kernel)
  have T := congrArg (fun q : ℚ => (q:ℝ)) exact_direct_source_coefficient
  push_cast at T
  have F : -(r*(chronologicalPoleCoefficient .direct 1:ℝ)*(r*(chronologicalPoleCoefficient .direct 2:ℝ)))/
      (r*(chronologicalPoleCoefficient .direct 0:ℝ)) =
      r*(-((chronologicalPoleCoefficient .direct 1:ℝ)*(chronologicalPoleCoefficient .direct 2:ℝ))/
        (chronologicalPoleCoefficient .direct 0:ℝ)) := by field_simp [hR,hK]
  rw [F,T]
  change c/d*(-9*(directSourceLRat:ℝ)^2/(16*(directSourceHRat:ℝ))) =
    -(9*c*(directSourceLRat:ℝ)^2)/(16*d*(directSourceHRat:ℝ))
  field_simp [hD,hH]

def directPhysicalQuadratic (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ)
    (qx qy : ℝ) : ℝ :=
  directReducedSecond c a ψ (directPhysicalUV (qx,qy)) (directPhysicalUV (qx,qy))/2
def directEntrancePhase (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) (ψ : UVEndpoint→ℝ)
    (q : ℝ) : ℝ :=
  (1/(directSourceStep c hc).tau-directReducedSecond c a ψ oldUVImpulse oldUVImpulse)*q^2/2
def directExitPhase (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) (ψ : UVEndpoint→ℝ)
    (q : ℝ) : ℝ :=
  (9*directReducedSecond c a ψ newUVImpulse newUVImpulse-1/(directSourceStep c hc).tau)*q^2/2

private theorem direct_inverse_time (c : ℝ) (hc : 0<c) :
    1/(directSourceStep c hc).tau=-3*(directSourceStep c hc).mixed := by
  let W := directSourceStep c hc
  change (1:ℝ)/(-(1:ℝ)/(1*3*W.mixed))=-3*W.mixed
  field_simp [W.mixed_neg.ne]

theorem actual_direct_physical_quadratic_phases (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (D : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), directSlicePole c a (z,ψ z)=0) (qx qy : ℝ) :
    directPhysicalQuadratic c a ψ qx qy=directExitPhase c a hc ψ qy-directEntrancePhase c a hc ψ qx+
      (qy-qx)^2/(2*(directSourceStep c hc).tau) := by
  let H := directReducedSecond c a ψ
  let W := directSourceStep c hc
  have E : directPhysicalUV (qx,qy)=qx•oldUVImpulse+(3*qy)•newUVImpulse := by
    ext <;> simp [directPhysicalUV,oldUVImpulse,newUVImpulse]
  have M : H newUVImpulse oldUVImpulse=W.mixed :=
    (direct_mixed_is_reduced_second c a ψ Z D S).symm.trans
      (exact_actual_direct_source_mixed c a hc ψ Z D S)
  have N : H oldUVImpulse newUVImpulse=W.mixed :=
    (exact_direct_reduced_second_symmetric c a hc ψ Z D S _ _).trans M
  have I : (1:ℝ)/W.tau=-3*W.mixed := direct_inverse_time c hc
  unfold directPhysicalQuadratic directExitPhase directEntrancePhase
  rw [E]
  change H (qx•oldUVImpulse+(3*qy)•newUVImpulse) (qx•oldUVImpulse+(3*qy)•newUVImpulse)/2 =
    (9*H newUVImpulse newUVImpulse-1/W.tau)*qy^2/2-
    (1/W.tau-H oldUVImpulse oldUVImpulse)*qx^2/2+(qy-qx)^2/(2*W.tau)
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,M,N,I]
  have R : (qy-qx)^2/(2*W.tau)=(1/W.tau)*(qy-qx)^2/2 := by
    rw [div_mul_eq_div_div_swap]
    ring
  rw [R,I]
  ring

def actualDirectDressedUnitary (ħ c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) : Wave ≃ₗᵢ[ℂ] Wave :=
  (boundaryPhaseUnitary ħ (-directEntrancePhase c a hc ψ) (by unfold directEntrancePhase; fun_prop)).trans
    ((reducedUnitary ħ (directSourceStep c hc).tau).trans
      (boundaryPhaseUnitary ħ (directExitPhase c a hc ψ) (by unfold directExitPhase; fun_prop)))

#print axioms exact_actual_direct_source_mixed
#print axioms actual_direct_physical_quadratic_phases
#print axioms actualDirectDressedUnitary
end
end SAQG.Causal.FacetTransport
