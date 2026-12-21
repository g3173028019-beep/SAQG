import Causal.ActualStationarySchur

/-! The full actual two-control Hessian after stationary pole elimination,
including both same-cut diagonal second variations. These are read from
the genuine anchored action, not inferred from the mixed coefficient. -/
namespace SAQG.Causal.FacetTransport
open Filter ContinuousLinearMap
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

def actualEndpointLift : UVEndpoint→L[ℝ]NorthLengthVariation :=
  actualLengthSlice.comp (.inl ℝ UVEndpoint ℝ)

@[simp] theorem actual_endpoint_lift_value (w : UVEndpoint) :
    actualEndpointLift w=w.1•oldUControl+w.2•newVControl := by
  change actualLengthSlice (w,0)=_
  simp

def actualRawSecond (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    NorthLengthVariation→L[ℝ](NorthLengthVariation→L[ℝ]ℝ) :=
  fderiv ℝ (fderiv ℝ (actualRegisteredTotal c a)) 0

def actualReducedSecond (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ) :
    UVEndpoint→L[ℝ](UVEndpoint→L[ℝ]ℝ) :=
  fderiv ℝ (fderiv ℝ (actualStationaryReduced c a ψ)) 0

def actualStationaryLiftD (ψ : UVEndpoint→ℝ) (z : UVEndpoint) :
    UVEndpoint→L[ℝ]NorthLengthVariation :=
  actualLengthSlice.comp ((ContinuousLinearMap.id ℝ UVEndpoint).prod (fderiv ℝ ψ z))

theorem actual_stationary_lift_derivative (ψ : UVEndpoint→ℝ) (z : UVEndpoint)
    (A : DifferentiableAt ℝ ψ z) : HasFDerivAt (actualStationaryLift ψ) (actualStationaryLiftD ψ z) z :=
  actualLengthSlice.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk A.hasFDerivAt)

theorem actual_stationary_lift_derivative_value (ψ : UVEndpoint→ℝ) (z w : UVEndpoint) :
    actualStationaryLiftD ψ z w=actualEndpointLift w+(fderiv ℝ ψ z w)•northPoleImpulse := by
  change actualLengthSlice (w,(fderiv ℝ ψ z) w)=_
  simp

private theorem actual_total_reference_smooth2 (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    ContDiffAt ℝ 2 (actualRegisteredTotal c a) 0 :=
  actual_registered_total_smooth 2 0 actual_closed_reference_branch
    actual_exterior_branch_eventually_open.self_of_nhds c a

theorem actual_raw_second_symmetric (c : ℝ) (a : RegisteredOpenHinge→ℝ) (u v : NorthLengthVariation) :
    actualRawSecond c a u v=actualRawSecond c a v u :=
  ((actual_total_reference_smooth2 c a).isSymmSndFDerivAt (by simp)) u v

private theorem stationary_section_derivatives_near {ψ : UVEndpoint→ℝ}
    (C : ContDiffAt ℝ 1 ψ 0) :
    ∀ᶠ z in 𝓝 (0:UVEndpoint), DifferentiableAt ℝ ψ z := by
  obtain ⟨_,⟨U,hU,H⟩,_⟩ := (contDiffAt_succ_iff_hasFDerivAt (n:=0)).1 (by simpa using C)
  have HU : ∀ᶠ z in 𝓝 (0:UVEndpoint), z∈U := hU
  exact HU.mono (fun z hz => (H z hz).differentiableAt)

private theorem stationary_at_zero {ψ : UVEndpoint→ℝ} (Z : ψ 0=0) :
    actualStationaryLift ψ 0=0 := by simp [actualStationaryLift,Z]

private theorem true_gradient_envelope (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ)
    (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) :
    fderiv ℝ (actualStationaryReduced c a ψ) =ᶠ[𝓝 (0:UVEndpoint)]
      (fun z => (fderiv ℝ (actualRegisteredTotal c a) (actualStationaryLift ψ z)).comp actualEndpointLift) := by
  obtain ⟨U,ho,h0,hU⟩ := actual_open_and_interior_common_neighborhood
  have H0 : ∀ᶠ d in 𝓝 (0:NorthLengthVariation), d∈U := ho.mem_nhds h0
  have L := (actual_stationary_lift_derivative ψ 0 (C.differentiableAt (by norm_num))).continuousAt
  have H : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualStationaryLift ψ z∈U :=
    L.eventually (by simpa only [stationary_at_zero Z] using H0)
  filter_upwards [H,S,stationary_section_derivatives_near C] with z hz hs hd
  let s := actualStationaryLift ψ z
  have D := ((actual_registered_total_smooth 1 s (hU s hz).1 (hU s hz).2 c a).differentiableAt
    (by norm_num)).hasFDerivAt.comp z (actual_stationary_lift_derivative ψ z hd)
  have Q : fderiv ℝ (actualStationaryReduced c a ψ) z =
      (fderiv ℝ (actualRegisteredTotal c a) s).comp (actualStationaryLiftD ψ z) := D.fderiv
  rw [Q]
  apply ContinuousLinearMap.ext
  intro w
  have hs' : fderiv ℝ (actualRegisteredTotal c a) s northPoleImpulse=0 := hs
  simp only [comp_apply,actual_stationary_lift_derivative_value,map_add,map_smul,hs',smul_zero,add_zero]
  rfl

private theorem actual_raw_gradient_d (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    HasFDerivAt (fderiv ℝ (actualRegisteredTotal c a)) (actualRawSecond c a) 0 :=
  ((actual_total_reference_smooth2 c a).fderiv_right (m:=1) (by norm_num)).differentiableAt
    (by norm_num) |>.hasFDerivAt

theorem actual_reduced_second_readback (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ)
    (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) :
    HasFDerivAt (fderiv ℝ (actualStationaryReduced c a ψ))
      (((compL ℝ UVEndpoint NorthLengthVariation ℝ).flip actualEndpointLift).comp
        ((actualRawSecond c a).comp (actualStationaryLiftD ψ 0))) 0 := by
  have D := actual_stationary_lift_derivative ψ 0 (C.differentiableAt (by norm_num))
  have G : HasFDerivAt (fderiv ℝ (actualRegisteredTotal c a)) (actualRawSecond c a)
      (actualStationaryLift ψ 0) := by
    rw [stationary_at_zero Z]
    exact actual_raw_gradient_d c a
  have J := G.comp 0 D
  let T := (compL ℝ UVEndpoint NorthLengthVariation ℝ).flip actualEndpointLift
  have V := T.hasFDerivAt.comp 0 J
  exact V.congr_of_eventuallyEq (true_gradient_envelope c a ψ Z C S)

theorem exact_actual_raw_pole_row (c : ℝ) (a : RegisteredOpenHinge→ℝ) (i : Fin 3) :
    actualRawSecond c a (referenceControl i) northPoleImpulse=actualPoleRowAtRef c i := by
  have A := (actual_raw_gradient_d c a).clm_apply (hasFDerivAt_const northPoleImpulse (0:NorthLengthVariation))
  have B : fderiv ℝ (actualPoleMap c a) 0=(actualRawSecond c a).flip northPoleImpulse := by
    change fderiv ℝ (fun d => (fderiv ℝ (actualRegisteredTotal c a) d) northPoleImpulse) 0 =
      (actualRawSecond c a).flip northPoleImpulse
    simpa only [comp_zero,zero_add] using A.fderiv
  have E := exact_actual_anchored_reference_pole_hessian c a i
  change fderiv ℝ (actualPoleMap c a) 0 (referenceControl i)=actualPoleRowAtRef c i at E
  rw [B] at E
  exact E

theorem actual_stationary_lift_pole_slope (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) (w : UVEndpoint) :
    fderiv ℝ ψ 0 w = -(actualRawSecond c a (actualEndpointLift w) northPoleImpulse)/actualPoleRowAtRef c 0 := by
  have D := actual_stationary_lift_derivative ψ 0 (C.differentiableAt (by norm_num))
  have G : HasFDerivAt (fderiv ℝ (actualRegisteredTotal c a)) (actualRawSecond c a)
      (actualStationaryLift ψ 0) := by
    rw [stationary_at_zero Z]
    exact actual_raw_gradient_d c a
  have G' := (G.comp 0 D).clm_apply (hasFDerivAt_const northPoleImpulse (0:UVEndpoint))
  have Q : HasFDerivAt (actualPoleMap c a ∘ actualStationaryLift ψ)
      (((actualRawSecond c a).comp (actualStationaryLiftD ψ 0)).flip northPoleImpulse) 0 := by
    change HasFDerivAt (fun z => (fderiv ℝ (actualRegisteredTotal c a) (actualStationaryLift ψ z)) northPoleImpulse)
      (((actualRawSecond c a).comp (actualStationaryLiftD ψ 0)).flip northPoleImpulse) 0
    simpa only [Function.comp_apply,comp_zero,zero_add] using G'
  have SS : (actualPoleMap c a ∘ actualStationaryLift ψ)=ᶠ[𝓝 (0:UVEndpoint)] (fun _ => (0:ℝ)) := S
  have J := ((hasFDerivAt_const (0:ℝ) (0:UVEndpoint)).congr_of_eventuallyEq SS).unique Q
  have T := congrArg (fun M : UVEndpoint→L[ℝ]ℝ => M w) J
  have R : actualRawSecond c a northPoleImpulse northPoleImpulse=actualPoleRowAtRef c 0 := by
    rw [← reference_control_zero_is_pole]
    simpa only [reference_control_zero_is_pole] using exact_actual_raw_pole_row c a 0
  simp only [zero_apply,flip_apply,comp_apply,actual_stationary_lift_derivative_value,map_add,map_smul,
    add_apply,smul_apply,smul_eq_mul,R] at T
  exact (eq_div_iff (actual_pole_row_nondegenerate c hc)).2 (by linarith)

theorem exact_actual_full_uv_schur (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) (w v : UVEndpoint) :
    actualReducedSecond c a ψ w v =
      actualRawSecond c a (actualEndpointLift w) (actualEndpointLift v) -
      actualRawSecond c a (actualEndpointLift w) northPoleImpulse*
      actualRawSecond c a (actualEndpointLift v) northPoleImpulse/actualPoleRowAtRef c 0 := by
  unfold actualReducedSecond
  rw [(actual_reduced_second_readback c a ψ Z C S).fderiv]
  simp only [comp_apply,flip_apply,compL_apply,actual_stationary_lift_derivative_value,map_add,map_smul,
    add_apply,smul_apply,smul_eq_mul,actual_stationary_lift_pole_slope c a hc ψ Z C S]
  rw [actual_raw_second_symmetric c a northPoleImpulse (actualEndpointLift v)]
  ring

theorem exact_actual_old_diagonal_schur (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) :
    actualReducedSecond c a ψ oldUVImpulse oldUVImpulse =
      actualRawSecond c a oldUControl oldUControl-(actualPoleRowAtRef c 1)^2/actualPoleRowAtRef c 0 := by
  rw [exact_actual_full_uv_schur c a hc ψ Z C S]
  simp only [actual_endpoint_lift_value,oldUVImpulse,one_smul,zero_smul,add_zero,pow_two]
  change _ - actualRawSecond c a (referenceControl 1) northPoleImpulse*
    actualRawSecond c a (referenceControl 1) northPoleImpulse/actualPoleRowAtRef c 0 = _
  rw [exact_actual_raw_pole_row]

theorem exact_actual_new_diagonal_schur (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) :
    actualReducedSecond c a ψ newUVImpulse newUVImpulse =
      actualRawSecond c a newVControl newVControl-(actualPoleRowAtRef c 2)^2/actualPoleRowAtRef c 0 := by
  rw [exact_actual_full_uv_schur c a hc ψ Z C S]
  simp only [actual_endpoint_lift_value,newUVImpulse,one_smul,zero_smul,zero_add,pow_two]
  change _ - actualRawSecond c a (referenceControl 2) northPoleImpulse*
    actualRawSecond c a (referenceControl 2) northPoleImpulse/actualPoleRowAtRef c 0 = _
  rw [exact_actual_raw_pole_row]

theorem exact_actual_reduced_second_symmetric (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) (w v : UVEndpoint) :
    actualReducedSecond c a ψ w v=actualReducedSecond c a ψ v w := by
  rw [exact_actual_full_uv_schur c a hc ψ Z C S,exact_actual_full_uv_schur c a hc ψ Z C S,
    actual_raw_second_symmetric c a (actualEndpointLift w) (actualEndpointLift v)]
  ring

theorem actual_mixed_is_reduced_second (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) :
    actualReducedUVMixed c a ψ=actualReducedSecond c a ψ newUVImpulse oldUVImpulse := by
  have D := (actual_reduced_second_readback c a ψ Z C S).clm_apply
    (hasFDerivAt_const oldUVImpulse (0:UVEndpoint))
  unfold actualReducedUVMixed actualReducedSecond
  rw [(actual_reduced_second_readback c a ψ Z C S).fderiv]
  simpa only [comp_zero,zero_add,flip_apply] using congrArg
    (fun M : UVEndpoint→L[ℝ]ℝ => M newUVImpulse) D.fderiv

#print axioms exact_actual_full_uv_schur
#print axioms exact_actual_old_diagonal_schur
#print axioms exact_actual_new_diagonal_schur
#print axioms actual_mixed_is_reduced_second
end
end SAQG.Causal.FacetTransport
