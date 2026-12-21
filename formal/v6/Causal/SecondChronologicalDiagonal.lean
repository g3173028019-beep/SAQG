import Causal.SecondChronologicalStationary

/-! Both exact same-cut diagonal rows of the independently registered
2→3 step, from its own second anchored action. -/
namespace SAQG.Causal.FacetTransport
open Filter ContinuousLinearMap
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

def secondEndpointLift : UVEndpoint→L[ℝ]NorthLengthVariation :=
  secondChronologicalLinearSlice.comp (.inl ℝ UVEndpoint ℝ)

@[simp] theorem second_endpoint_lift_value (w : UVEndpoint) :
    secondEndpointLift w=w.1•secondOldControl+w.2•secondNewControl := by
  change secondChronologicalLinearSlice (w,0)=_
  simp

def secondRawSecond (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    NorthLengthVariation→L[ℝ](NorthLengthVariation→L[ℝ]ℝ) :=
  fderiv ℝ (fderiv ℝ (secondChronologicalTotal c a)) 0

def secondReducedSecond (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ) :
    UVEndpoint→L[ℝ](UVEndpoint→L[ℝ]ℝ) :=
  fderiv ℝ (fderiv ℝ (secondStationaryReduced c a ψ)) 0

def secondStationaryLiftD (ψ : UVEndpoint→ℝ) (z : UVEndpoint) :
    UVEndpoint→L[ℝ]NorthLengthVariation :=
  secondChronologicalLinearSlice.comp ((ContinuousLinearMap.id ℝ UVEndpoint).prod (fderiv ℝ ψ z))

theorem second_stationary_lift_derivative (ψ : UVEndpoint→ℝ) (z : UVEndpoint)
    (A : DifferentiableAt ℝ ψ z) : HasFDerivAt (secondStationaryLift ψ) (secondStationaryLiftD ψ z) z :=
  secondChronologicalLinearSlice.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk A.hasFDerivAt)

theorem second_stationary_lift_derivative_value (ψ : UVEndpoint→ℝ) (z w : UVEndpoint) :
    secondStationaryLiftD ψ z w=secondEndpointLift w+(fderiv ℝ ψ z w)•northPoleImpulse := by
  change secondChronologicalLinearSlice (w,(fderiv ℝ ψ z) w)=_
  simp

private theorem actual_total_reference_smooth2 (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    ContDiffAt ℝ 2 (secondChronologicalTotal c a) 0 := by
  obtain ⟨S,_,h0,H⟩ := second_chronological_neighborhood
  exact second_chronological_total_smooth 2 0 (H 0 h0).1 (H 0 h0).2 c a

theorem second_raw_second_symmetric (c : ℝ) (a : RegisteredOpenHinge→ℝ) (u v : NorthLengthVariation) :
    secondRawSecond c a u v=secondRawSecond c a v u :=
  ((actual_total_reference_smooth2 c a).isSymmSndFDerivAt (by simp)) u v

private theorem stationary_section_derivatives_near {ψ : UVEndpoint→ℝ}
    (C : ContDiffAt ℝ 1 ψ 0) :
    ∀ᶠ z in 𝓝 (0:UVEndpoint), DifferentiableAt ℝ ψ z := by
  obtain ⟨_,⟨U,hU,H⟩,_⟩ := (contDiffAt_succ_iff_hasFDerivAt (n:=0)).1 (by simpa using C)
  have HU : ∀ᶠ z in 𝓝 (0:UVEndpoint), z∈U := hU
  exact HU.mono (fun z hz => (H z hz).differentiableAt)

private theorem stationary_at_zero {ψ : UVEndpoint→ℝ} (Z : ψ 0=0) :
    secondStationaryLift ψ 0=0 := by simp [secondStationaryLift,Z]

private theorem true_gradient_envelope (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ)
    (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c a (z,ψ z)=0) :
    fderiv ℝ (secondStationaryReduced c a ψ) =ᶠ[𝓝 (0:UVEndpoint)]
      (fun z => (fderiv ℝ (secondChronologicalTotal c a) (secondStationaryLift ψ z)).comp secondEndpointLift) := by
  obtain ⟨U,ho,h0,hU⟩ := second_chronological_neighborhood
  have H0 : ∀ᶠ d in 𝓝 (0:NorthLengthVariation), d∈U := ho.mem_nhds h0
  have L := (second_stationary_lift_derivative ψ 0 (C.differentiableAt (by norm_num))).continuousAt
  have H : ∀ᶠ z in 𝓝 (0:UVEndpoint), secondStationaryLift ψ z∈U :=
    L.eventually (by simpa only [stationary_at_zero Z] using H0)
  filter_upwards [H,S,stationary_section_derivatives_near C] with z hz hs hd
  let s := secondStationaryLift ψ z
  have D := ((second_chronological_total_smooth 1 s (hU s hz).1 (hU s hz).2 c a).differentiableAt
    (by norm_num)).hasFDerivAt.comp z (second_stationary_lift_derivative ψ z hd)
  have Q : fderiv ℝ (secondStationaryReduced c a ψ) z =
      (fderiv ℝ (secondChronologicalTotal c a) s).comp (secondStationaryLiftD ψ z) := D.fderiv
  rw [Q]
  apply ContinuousLinearMap.ext
  intro w
  have hs' : fderiv ℝ (secondChronologicalTotal c a) s northPoleImpulse=0 := hs
  simp only [comp_apply,second_stationary_lift_derivative_value,map_add,map_smul,hs',smul_zero,add_zero]
  rfl

private theorem actual_raw_gradient_d (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    HasFDerivAt (fderiv ℝ (secondChronologicalTotal c a)) (secondRawSecond c a) 0 :=
  ((actual_total_reference_smooth2 c a).fderiv_right (m:=1) (by norm_num)).differentiableAt
    (by norm_num) |>.hasFDerivAt

theorem second_reduced_second_readback (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ)
    (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c a (z,ψ z)=0) :
    HasFDerivAt (fderiv ℝ (secondStationaryReduced c a ψ))
      (((compL ℝ UVEndpoint NorthLengthVariation ℝ).flip secondEndpointLift).comp
        ((secondRawSecond c a).comp (secondStationaryLiftD ψ 0))) 0 := by
  have D := second_stationary_lift_derivative ψ 0 (C.differentiableAt (by norm_num))
  have G : HasFDerivAt (fderiv ℝ (secondChronologicalTotal c a)) (secondRawSecond c a)
      (secondStationaryLift ψ 0) := by
    rw [stationary_at_zero Z]
    exact actual_raw_gradient_d c a
  have J := G.comp 0 D
  let T := (compL ℝ UVEndpoint NorthLengthVariation ℝ).flip secondEndpointLift
  have V := T.hasFDerivAt.comp 0 J
  exact V.congr_of_eventuallyEq (true_gradient_envelope c a ψ Z C S)

theorem exact_second_raw_pole_row (c : ℝ) (a : RegisteredOpenHinge→ℝ) (i : Fin 3) :
    secondRawSecond c a (chronControl .second i) northPoleImpulse=secondPoleRow c i := by
  have A := (actual_raw_gradient_d c a).clm_apply (hasFDerivAt_const northPoleImpulse (0:NorthLengthVariation))
  have B : fderiv ℝ (secondChronologicalPole c a) 0=(secondRawSecond c a).flip northPoleImpulse := by
    change fderiv ℝ (fun d => (fderiv ℝ (secondChronologicalTotal c a) d) northPoleImpulse) 0 =
      (secondRawSecond c a).flip northPoleImpulse
    simpa only [comp_zero,zero_add] using A.fderiv
  have E := second_chronological_pole_derivatives c a i
  change fderiv ℝ (secondChronologicalPole c a) 0 (chronControl .second i)=secondPoleRow c i at E
  rw [B] at E
  exact E

theorem second_stationary_lift_pole_slope (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c a (z,ψ z)=0) (w : UVEndpoint) :
    fderiv ℝ ψ 0 w = -(secondRawSecond c a (secondEndpointLift w) northPoleImpulse)/secondPoleRow c 0 := by
  have D := second_stationary_lift_derivative ψ 0 (C.differentiableAt (by norm_num))
  have G : HasFDerivAt (fderiv ℝ (secondChronologicalTotal c a)) (secondRawSecond c a)
      (secondStationaryLift ψ 0) := by
    rw [stationary_at_zero Z]
    exact actual_raw_gradient_d c a
  have G' := (G.comp 0 D).clm_apply (hasFDerivAt_const northPoleImpulse (0:UVEndpoint))
  have Q : HasFDerivAt (secondChronologicalPole c a ∘ secondStationaryLift ψ)
      (((secondRawSecond c a).comp (secondStationaryLiftD ψ 0)).flip northPoleImpulse) 0 := by
    change HasFDerivAt (fun z => (fderiv ℝ (secondChronologicalTotal c a) (secondStationaryLift ψ z)) northPoleImpulse)
      (((secondRawSecond c a).comp (secondStationaryLiftD ψ 0)).flip northPoleImpulse) 0
    simpa only [Function.comp_apply,comp_zero,zero_add] using G'
  have SS : (secondChronologicalPole c a ∘ secondStationaryLift ψ)=ᶠ[𝓝 (0:UVEndpoint)] (fun _ => (0:ℝ)) := S
  have J := ((hasFDerivAt_const (0:ℝ) (0:UVEndpoint)).congr_of_eventuallyEq SS).unique Q
  have T := congrArg (fun M : UVEndpoint→L[ℝ]ℝ => M w) J
  have R : secondRawSecond c a northPoleImpulse northPoleImpulse=secondPoleRow c 0 := by
    rw [← chron_control_zero .second]
    simpa only [chron_control_zero .second] using exact_second_raw_pole_row c a 0
  simp only [zero_apply,flip_apply,comp_apply,second_stationary_lift_derivative_value,map_add,map_smul,
    add_apply,smul_apply,smul_eq_mul,R] at T
  exact (eq_div_iff (second_pole_row_nondegenerate c hc)).2 (by linarith)

theorem exact_second_full_uv_schur (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c a (z,ψ z)=0) (w v : UVEndpoint) :
    secondReducedSecond c a ψ w v =
      secondRawSecond c a (secondEndpointLift w) (secondEndpointLift v) -
      secondRawSecond c a (secondEndpointLift w) northPoleImpulse*
      secondRawSecond c a (secondEndpointLift v) northPoleImpulse/secondPoleRow c 0 := by
  unfold secondReducedSecond
  rw [(second_reduced_second_readback c a ψ Z C S).fderiv]
  simp only [comp_apply,flip_apply,compL_apply,second_stationary_lift_derivative_value,map_add,map_smul,
    add_apply,smul_apply,smul_eq_mul,second_stationary_lift_pole_slope c a hc ψ Z C S]
  rw [second_raw_second_symmetric c a northPoleImpulse (secondEndpointLift v)]
  ring

theorem exact_second_old_diagonal_schur (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c a (z,ψ z)=0) :
    secondReducedSecond c a ψ oldUVImpulse oldUVImpulse =
      secondRawSecond c a secondOldControl secondOldControl-(secondPoleRow c 1)^2/secondPoleRow c 0 := by
  rw [exact_second_full_uv_schur c a hc ψ Z C S]
  simp only [second_endpoint_lift_value,oldUVImpulse,one_smul,zero_smul,add_zero,pow_two]
  change _ - secondRawSecond c a (chronControl .second 1) northPoleImpulse*
    secondRawSecond c a (chronControl .second 1) northPoleImpulse/secondPoleRow c 0 = _
  rw [exact_second_raw_pole_row]

theorem exact_second_new_diagonal_schur (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c a (z,ψ z)=0) :
    secondReducedSecond c a ψ newUVImpulse newUVImpulse =
      secondRawSecond c a secondNewControl secondNewControl-(secondPoleRow c 2)^2/secondPoleRow c 0 := by
  rw [exact_second_full_uv_schur c a hc ψ Z C S]
  simp only [second_endpoint_lift_value,newUVImpulse,one_smul,zero_smul,zero_add,pow_two]
  change _ - secondRawSecond c a (chronControl .second 2) northPoleImpulse*
    secondRawSecond c a (chronControl .second 2) northPoleImpulse/secondPoleRow c 0 = _
  rw [exact_second_raw_pole_row]

theorem exact_second_reduced_second_symmetric (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c a (z,ψ z)=0) (w v : UVEndpoint) :
    secondReducedSecond c a ψ w v=secondReducedSecond c a ψ v w := by
  rw [exact_second_full_uv_schur c a hc ψ Z C S,exact_second_full_uv_schur c a hc ψ Z C S,
    second_raw_second_symmetric c a (secondEndpointLift w) (secondEndpointLift v)]
  ring

theorem second_mixed_is_reduced_second (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c a (z,ψ z)=0) :
    secondReducedUVMixed c a ψ=secondReducedSecond c a ψ newUVImpulse oldUVImpulse := by
  have D := (second_reduced_second_readback c a ψ Z C S).clm_apply
    (hasFDerivAt_const oldUVImpulse (0:UVEndpoint))
  unfold secondReducedUVMixed secondReducedSecond
  rw [(second_reduced_second_readback c a ψ Z C S).fderiv]
  simpa only [comp_zero,zero_add,flip_apply] using congrArg
    (fun M : UVEndpoint→L[ℝ]ℝ => M newUVImpulse) D.fderiv

#print axioms exact_second_full_uv_schur
#print axioms exact_second_old_diagonal_schur
#print axioms exact_second_new_diagonal_schur
#print axioms second_mixed_is_reduced_second
end
end SAQG.Causal.FacetTransport
