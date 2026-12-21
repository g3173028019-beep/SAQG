import Causal.DirectChronologicalStationary

/-! Genuine direct 1→3 diagonal reduction in the true length packet,
anchored on its own strict flat registered neighborhood. -/
namespace SAQG.Causal.FacetTransport
open Filter ContinuousLinearMap
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

def directEndpointLift : UVEndpoint→L[ℝ]NorthLengthVariation :=
  directChronologicalLinearSlice.comp (.inl ℝ UVEndpoint ℝ)

@[simp] theorem direct_endpoint_lift_value (w : UVEndpoint) :
    directEndpointLift w=w.1•directOldControl+w.2•directNewControl := by
  change directChronologicalLinearSlice (w,0)=_
  simp

def directRawSecond (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    NorthLengthVariation→L[ℝ](NorthLengthVariation→L[ℝ]ℝ) :=
  fderiv ℝ (fderiv ℝ (directChronologicalTotal c a)) 0

def directReducedSecond (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ) :
    UVEndpoint→L[ℝ](UVEndpoint→L[ℝ]ℝ) :=
  fderiv ℝ (fderiv ℝ (directStationaryReduced c a ψ)) 0

def directStationaryLiftD (ψ : UVEndpoint→ℝ) (z : UVEndpoint) :
    UVEndpoint→L[ℝ]NorthLengthVariation :=
  directChronologicalLinearSlice.comp ((ContinuousLinearMap.id ℝ UVEndpoint).prod (fderiv ℝ ψ z))

theorem direct_stationary_lift_derivative (ψ : UVEndpoint→ℝ) (z : UVEndpoint)
    (A : DifferentiableAt ℝ ψ z) : HasFDerivAt (directStationaryLift ψ) (directStationaryLiftD ψ z) z :=
  directChronologicalLinearSlice.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk A.hasFDerivAt)

theorem direct_stationary_lift_derivative_value (ψ : UVEndpoint→ℝ) (z w : UVEndpoint) :
    directStationaryLiftD ψ z w=directEndpointLift w+(fderiv ℝ ψ z w)•northPoleImpulse := by
  change directChronologicalLinearSlice (w,(fderiv ℝ ψ z) w)=_
  simp

private theorem actual_total_reference_smooth2 (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    ContDiffAt ℝ 2 (directChronologicalTotal c a) 0 := by
  obtain ⟨S,_,h0,H⟩ := direct_chronological_neighborhood
  exact direct_chronological_total_smooth 2 0 (H 0 h0).1 (H 0 h0).2 c a

theorem direct_raw_second_symmetric (c : ℝ) (a : RegisteredOpenHinge→ℝ) (u v : NorthLengthVariation) :
    directRawSecond c a u v=directRawSecond c a v u :=
  ((actual_total_reference_smooth2 c a).isSymmSndFDerivAt (by simp)) u v

private theorem stationary_section_derivatives_near {ψ : UVEndpoint→ℝ}
    (C : ContDiffAt ℝ 1 ψ 0) :
    ∀ᶠ z in 𝓝 (0:UVEndpoint), DifferentiableAt ℝ ψ z := by
  obtain ⟨_,⟨U,hU,H⟩,_⟩ := (contDiffAt_succ_iff_hasFDerivAt (n:=0)).1 (by simpa using C)
  have HU : ∀ᶠ z in 𝓝 (0:UVEndpoint), z∈U := hU
  exact HU.mono (fun z hz => (H z hz).differentiableAt)

private theorem stationary_at_zero {ψ : UVEndpoint→ℝ} (Z : ψ 0=0) :
    directStationaryLift ψ 0=0 := by simp [directStationaryLift,Z]

private theorem true_gradient_envelope (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ)
    (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), directSlicePole c a (z,ψ z)=0) :
    fderiv ℝ (directStationaryReduced c a ψ) =ᶠ[𝓝 (0:UVEndpoint)]
      (fun z => (fderiv ℝ (directChronologicalTotal c a) (directStationaryLift ψ z)).comp directEndpointLift) := by
  obtain ⟨U,ho,h0,hU⟩ := direct_chronological_neighborhood
  have H0 : ∀ᶠ d in 𝓝 (0:NorthLengthVariation), d∈U := ho.mem_nhds h0
  have L := (direct_stationary_lift_derivative ψ 0 (C.differentiableAt (by norm_num))).continuousAt
  have H : ∀ᶠ z in 𝓝 (0:UVEndpoint), directStationaryLift ψ z∈U :=
    L.eventually (by simpa only [stationary_at_zero Z] using H0)
  filter_upwards [H,S,stationary_section_derivatives_near C] with z hz hs hd
  let s := directStationaryLift ψ z
  have D := ((direct_chronological_total_smooth 1 s (hU s hz).1 (hU s hz).2 c a).differentiableAt
    (by norm_num)).hasFDerivAt.comp z (direct_stationary_lift_derivative ψ z hd)
  have Q : fderiv ℝ (directStationaryReduced c a ψ) z =
      (fderiv ℝ (directChronologicalTotal c a) s).comp (directStationaryLiftD ψ z) := D.fderiv
  rw [Q]
  apply ContinuousLinearMap.ext
  intro w
  have hs' : fderiv ℝ (directChronologicalTotal c a) s northPoleImpulse=0 := hs
  simp only [comp_apply,direct_stationary_lift_derivative_value,map_add,map_smul,hs',smul_zero,add_zero]
  rfl

private theorem actual_raw_gradient_d (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    HasFDerivAt (fderiv ℝ (directChronologicalTotal c a)) (directRawSecond c a) 0 :=
  ((actual_total_reference_smooth2 c a).fderiv_right (m:=1) (by norm_num)).differentiableAt
    (by norm_num) |>.hasFDerivAt

theorem direct_reduced_second_readback (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ)
    (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), directSlicePole c a (z,ψ z)=0) :
    HasFDerivAt (fderiv ℝ (directStationaryReduced c a ψ))
      (((compL ℝ UVEndpoint NorthLengthVariation ℝ).flip directEndpointLift).comp
        ((directRawSecond c a).comp (directStationaryLiftD ψ 0))) 0 := by
  have D := direct_stationary_lift_derivative ψ 0 (C.differentiableAt (by norm_num))
  have G : HasFDerivAt (fderiv ℝ (directChronologicalTotal c a)) (directRawSecond c a)
      (directStationaryLift ψ 0) := by
    rw [stationary_at_zero Z]
    exact actual_raw_gradient_d c a
  have J := G.comp 0 D
  let T := (compL ℝ UVEndpoint NorthLengthVariation ℝ).flip directEndpointLift
  have V := T.hasFDerivAt.comp 0 J
  exact V.congr_of_eventuallyEq (true_gradient_envelope c a ψ Z C S)

theorem exact_direct_raw_pole_row (c : ℝ) (a : RegisteredOpenHinge→ℝ) (i : Fin 3) :
    directRawSecond c a (chronControl .direct i) northPoleImpulse=directPoleRow c i := by
  have A := (actual_raw_gradient_d c a).clm_apply (hasFDerivAt_const northPoleImpulse (0:NorthLengthVariation))
  have B : fderiv ℝ (directChronologicalPole c a) 0=(directRawSecond c a).flip northPoleImpulse := by
    change fderiv ℝ (fun d => (fderiv ℝ (directChronologicalTotal c a) d) northPoleImpulse) 0 =
      (directRawSecond c a).flip northPoleImpulse
    simpa only [comp_zero,zero_add] using A.fderiv
  have E := direct_chronological_pole_derivatives c a i
  change fderiv ℝ (directChronologicalPole c a) 0 (chronControl .direct i)=directPoleRow c i at E
  rw [B] at E
  exact E

theorem direct_stationary_lift_pole_slope (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), directSlicePole c a (z,ψ z)=0) (w : UVEndpoint) :
    fderiv ℝ ψ 0 w = -(directRawSecond c a (directEndpointLift w) northPoleImpulse)/directPoleRow c 0 := by
  have D := direct_stationary_lift_derivative ψ 0 (C.differentiableAt (by norm_num))
  have G : HasFDerivAt (fderiv ℝ (directChronologicalTotal c a)) (directRawSecond c a)
      (directStationaryLift ψ 0) := by
    rw [stationary_at_zero Z]
    exact actual_raw_gradient_d c a
  have G' := (G.comp 0 D).clm_apply (hasFDerivAt_const northPoleImpulse (0:UVEndpoint))
  have Q : HasFDerivAt (directChronologicalPole c a ∘ directStationaryLift ψ)
      (((directRawSecond c a).comp (directStationaryLiftD ψ 0)).flip northPoleImpulse) 0 := by
    change HasFDerivAt (fun z => (fderiv ℝ (directChronologicalTotal c a) (directStationaryLift ψ z)) northPoleImpulse)
      (((directRawSecond c a).comp (directStationaryLiftD ψ 0)).flip northPoleImpulse) 0
    simpa only [Function.comp_apply,comp_zero,zero_add] using G'
  have SS : (directChronologicalPole c a ∘ directStationaryLift ψ)=ᶠ[𝓝 (0:UVEndpoint)] (fun _ => (0:ℝ)) := S
  have J := ((hasFDerivAt_const (0:ℝ) (0:UVEndpoint)).congr_of_eventuallyEq SS).unique Q
  have T := congrArg (fun M : UVEndpoint→L[ℝ]ℝ => M w) J
  have R : directRawSecond c a northPoleImpulse northPoleImpulse=directPoleRow c 0 := by
    rw [← chron_control_zero .direct]
    simpa only [chron_control_zero .direct] using exact_direct_raw_pole_row c a 0
  simp only [zero_apply,flip_apply,comp_apply,direct_stationary_lift_derivative_value,map_add,map_smul,
    add_apply,smul_apply,smul_eq_mul,R] at T
  exact (eq_div_iff (direct_pole_row_nondegenerate c hc)).2 (by linarith)

theorem exact_direct_full_uv_schur (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), directSlicePole c a (z,ψ z)=0) (w v : UVEndpoint) :
    directReducedSecond c a ψ w v =
      directRawSecond c a (directEndpointLift w) (directEndpointLift v) -
      directRawSecond c a (directEndpointLift w) northPoleImpulse*
      directRawSecond c a (directEndpointLift v) northPoleImpulse/directPoleRow c 0 := by
  unfold directReducedSecond
  rw [(direct_reduced_second_readback c a ψ Z C S).fderiv]
  simp only [comp_apply,flip_apply,compL_apply,direct_stationary_lift_derivative_value,map_add,map_smul,
    add_apply,smul_apply,smul_eq_mul,direct_stationary_lift_pole_slope c a hc ψ Z C S]
  rw [direct_raw_second_symmetric c a northPoleImpulse (directEndpointLift v)]
  ring

theorem exact_direct_old_diagonal_schur (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), directSlicePole c a (z,ψ z)=0) :
    directReducedSecond c a ψ oldUVImpulse oldUVImpulse =
      directRawSecond c a directOldControl directOldControl-(directPoleRow c 1)^2/directPoleRow c 0 := by
  rw [exact_direct_full_uv_schur c a hc ψ Z C S]
  simp only [direct_endpoint_lift_value,oldUVImpulse,one_smul,zero_smul,add_zero,pow_two]
  change _ - directRawSecond c a (chronControl .direct 1) northPoleImpulse*
    directRawSecond c a (chronControl .direct 1) northPoleImpulse/directPoleRow c 0 = _
  rw [exact_direct_raw_pole_row]

theorem exact_direct_new_diagonal_schur (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), directSlicePole c a (z,ψ z)=0) :
    directReducedSecond c a ψ newUVImpulse newUVImpulse =
      directRawSecond c a directNewControl directNewControl-(directPoleRow c 2)^2/directPoleRow c 0 := by
  rw [exact_direct_full_uv_schur c a hc ψ Z C S]
  simp only [direct_endpoint_lift_value,newUVImpulse,one_smul,zero_smul,zero_add,pow_two]
  change _ - directRawSecond c a (chronControl .direct 2) northPoleImpulse*
    directRawSecond c a (chronControl .direct 2) northPoleImpulse/directPoleRow c 0 = _
  rw [exact_direct_raw_pole_row]

theorem exact_direct_reduced_second_symmetric (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), directSlicePole c a (z,ψ z)=0) (w v : UVEndpoint) :
    directReducedSecond c a ψ w v=directReducedSecond c a ψ v w := by
  rw [exact_direct_full_uv_schur c a hc ψ Z C S,exact_direct_full_uv_schur c a hc ψ Z C S,
    direct_raw_second_symmetric c a (directEndpointLift w) (directEndpointLift v)]
  ring

theorem direct_mixed_is_reduced_second (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), directSlicePole c a (z,ψ z)=0) :
    directReducedUVMixed c a ψ=directReducedSecond c a ψ newUVImpulse oldUVImpulse := by
  have D := (direct_reduced_second_readback c a ψ Z C S).clm_apply
    (hasFDerivAt_const oldUVImpulse (0:UVEndpoint))
  unfold directReducedUVMixed directReducedSecond
  rw [(direct_reduced_second_readback c a ψ Z C S).fderiv]
  simpa only [comp_zero,zero_add,flip_apply] using congrArg
    (fun M : UVEndpoint→L[ℝ]ℝ => M newUVImpulse) D.fderiv

#print axioms exact_direct_full_uv_schur
#print axioms exact_direct_old_diagonal_schur
#print axioms exact_direct_new_diagonal_schur
#print axioms direct_mixed_is_reduced_second
end
end SAQG.Causal.FacetTransport
