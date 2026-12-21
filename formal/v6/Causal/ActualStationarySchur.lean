import Causal.ReferencePoleArithmetic
import Causal.ActualRawMixed
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Exact local stationary elimination for the *actual* nonsymmetric
reference, searching the pole with two true entrance/exit length controls.
The eliminated action is the full five/24-hinge anchored action itself. -/
namespace SAQG.Causal.FacetTransport
open Filter ContinuousLinearMap
open scoped Topology
noncomputable section
set_option maxHeartbeats 2500000

abbrev UVEndpoint := ℝ×ℝ
def oldUVImpulse : UVEndpoint := (1,0)
def newUVImpulse : UVEndpoint := (0,1)

def actualLengthSlice : (UVEndpoint×ℝ) →L[ℝ] NorthLengthVariation :=
  (((fst ℝ ℝ ℝ).comp (fst ℝ UVEndpoint ℝ)).smulRight oldUControl) +
  (((snd ℝ ℝ ℝ).comp (fst ℝ UVEndpoint ℝ)).smulRight newVControl) +
  (snd ℝ UVEndpoint ℝ).smulRight northPoleImpulse

@[simp] theorem actual_length_slice_value (z : UVEndpoint×ℝ) :
    actualLengthSlice z=z.1.1 • oldUControl+z.1.2 • newVControl+z.2 • northPoleImpulse := by
  simp [actualLengthSlice]

theorem reference_control_zero_is_pole : referenceControl 0=northPoleImpulse := by
  funext i
  simp [referenceControl,referenceControlSlot,northPoleImpulse,Pi.single_apply]

def actualPoleRowAtRef (c : ℝ) (k : Fin 3) : ℝ :=
  c*(referencePoleCoefficientRat k:ℝ)/√referenceCellVolumeSquare

theorem actual_pole_row_nondegenerate (c : ℝ) (hc : 0<c) : actualPoleRowAtRef c 0≠0 := by
  have hN : (referencePoleCoefficientRat 0:ℝ)≠0 := by norm_num [referencePoleCoefficientRat]
  have hD : 0<√referenceCellVolumeSquare := Real.sqrt_pos.2 (by norm_num [referenceCellVolumeSquare])
  exact div_ne_zero (mul_ne_zero hc.ne' hN) hD.ne'

def actualPoleMap (c : ℝ) (a : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation) : ℝ :=
  lengthDirectional (actualRegisteredTotal c a) d northPoleImpulse

def actualSlicePole (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    UVEndpoint×ℝ → ℝ := actualPoleMap c a ∘ actualLengthSlice

private theorem reference_total_c2 (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    ContDiffAt ℝ 2 (actualRegisteredTotal c a) 0 :=
  actual_registered_total_smooth 2 0 actual_closed_reference_branch
    actual_exterior_branch_eventually_open.self_of_nhds c a

private theorem directional_c1 {a : RegisteredOpenHinge→ℝ} {c : ℝ}
    (u : NorthLengthVariation) :
    ContDiffAt ℝ 1 (fun d => lengthDirectional (actualRegisteredTotal c a) d u) 0 :=
  ((reference_total_c2 c a).fderiv_right (by norm_num)).clm_apply contDiffAt_const

theorem actual_slice_pole_c1 (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    ContDiffAt ℝ 1 (actualSlicePole c a) 0 := by
  have C : ContDiffAt ℝ 1 (actualPoleMap c a) (actualLengthSlice 0) := by
    rw [map_zero]
    exact directional_c1 northPoleImpulse
  exact C.comp 0 actualLengthSlice.contDiff.contDiffAt

private theorem actual_pole_map_derivs (c : ℝ) (a : RegisteredOpenHinge→ℝ) (k : Fin 3) :
    fderiv ℝ (actualPoleMap c a) 0 (referenceControl k)=actualPoleRowAtRef c k :=
  exact_actual_anchored_reference_pole_hessian c a k

private theorem ref_uu (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    fderiv ℝ (actualPoleMap c a) 0 northPoleImpulse=actualPoleRowAtRef c 0 := by
  rw [← reference_control_zero_is_pole]
  exact actual_pole_map_derivs c a 0

private theorem real_linear_nonzero_invertible (F : ℝ →L[ℝ] ℝ) (h : F 1≠0) :
    F.IsInvertible := by
  have e (t : ℝ) : F t=t*F 1 := by
    simpa only [smul_eq_mul,mul_one] using F.map_smul t (1:ℝ)
  have hi : Function.Injective F := by
    intro u v E
    rw [e u,e v] at E
    exact (mul_right_cancel₀ h E)
  have hs : Function.Surjective F := by
    intro z
    refine ⟨z/F 1,?_⟩
    rw [e,div_mul_cancel₀ _ h]
  exact ⟨ContinuousLinearEquiv.ofBijective F (LinearMap.ker_eq_bot.2 hi)
    (LinearMap.range_eq_top.2 hs), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

theorem actual_slice_pole_partial_invertible (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) :
    ((fderiv ℝ (actualSlicePole c a) 0).comp (.inr ℝ UVEndpoint ℝ)).IsInvertible := by
  apply real_linear_nonzero_invertible
  have J := (directional_c1 (c:=c) (a:=a) northPoleImpulse).differentiableAt (by norm_num)
  have J' : DifferentiableAt ℝ (actualPoleMap c a) (actualLengthSlice 0) := by
    rw [map_zero]
    exact J
  have H := J'.hasFDerivAt.comp (0:UVEndpoint×ℝ) actualLengthSlice.hasFDerivAt
  have E : fderiv ℝ (actualSlicePole c a) 0=(fderiv ℝ (actualPoleMap c a) 0).comp actualLengthSlice := by
    have z : actualLengthSlice 0=0 := map_zero _
    simpa only [actualSlicePole,actualPoleMap, z] using H.fderiv
  rw [E]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,
    actual_length_slice_value,Prod.fst_zero,Prod.snd_zero,zero_smul,zero_add,one_smul]
  rw [ref_uu]
  exact actual_pole_row_nondegenerate c hc

theorem actual_stationary_pole_section (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) :
    ∃ ψ : UVEndpoint→ℝ, ψ 0=0 ∧ ContDiffAt ℝ 1 ψ 0 ∧
      (∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) ∧
      (∀ᶠ w in 𝓝 (0:UVEndpoint×ℝ), actualSlicePole c a w=0 ↔ ψ w.1=w.2) := by
  have C := actual_slice_pole_c1 c a
  have I := actual_slice_pole_partial_invertible c a hc
  have n : (1 : WithTop ℕ∞)≠0 := by norm_num
  have Z : actualSlicePole c a 0=0 := by
    simp only [actualSlicePole,Function.comp_apply,map_zero]
    exact actual_anchored_reference_pole_stationary c a
  refine ⟨C.implicitFunction n I,C.implicitFunction_apply_self n I,C.contDiffAt_implicitFunction n I,?_,?_⟩
  · simpa only [Z,Prod.fst_zero] using C.eventually_apply_implicitFunction n I
  · simpa only [Z] using C.eventually_apply_eq_iff_implicitFunction n I

def actualStationaryLift (ψ : UVEndpoint→ℝ) (z : UVEndpoint) : NorthLengthVariation :=
  actualLengthSlice (z,ψ z)
def actualStationaryReduced (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ) :
    UVEndpoint→ℝ := actualRegisteredTotal c a ∘ actualStationaryLift ψ

private theorem actual_lift_zero {ψ : UVEndpoint→ℝ} (Z : ψ 0=0) :
    actualStationaryLift ψ 0=0 := by
  simp [actualStationaryLift,Z]

private theorem actual_lift_derivative {ψ : UVEndpoint→ℝ} {z : UVEndpoint}
    (D : DifferentiableAt ℝ ψ z) :
    HasFDerivAt (actualStationaryLift ψ)
      (actualLengthSlice.comp ((ContinuousLinearMap.id ℝ UVEndpoint).prod (fderiv ℝ ψ z))) z :=
  actualLengthSlice.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk D.hasFDerivAt)

private theorem derivative_of_actual_fixed_direction
    (c : ℝ) (a : RegisteredOpenHinge→ℝ) (u : NorthLengthVariation) :
    HasFDerivAt (fun d => lengthDirectional (actualRegisteredTotal c a) d u)
      ((fderiv ℝ (fderiv ℝ (actualRegisteredTotal c a)) 0).flip u) 0 := by
  have C := ((reference_total_c2 c a).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  simpa only [lengthDirectional,comp_zero,zero_add] using
    C.hasFDerivAt.clm_apply (hasFDerivAt_const u (0:NorthLengthVariation))

private theorem actual_fixed_direction_eval (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (u v : NorthLengthVariation) :
    (fderiv ℝ (fderiv ℝ (actualRegisteredTotal c a)) 0).flip u v =
      lengthDirectional (fun d => lengthDirectional (actualRegisteredTotal c a) d u) 0 v :=
  congrArg (fun L : NorthLengthVariation→L[ℝ] ℝ => L v)
    (derivative_of_actual_fixed_direction c a u).fderiv.symm

private theorem actual_fixed_differential_symmetry (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (u v : NorthLengthVariation) :
    fderiv ℝ (fun d => lengthDirectional (actualRegisteredTotal c a) d u) 0 v =
    fderiv ℝ (fun d => lengthDirectional (actualRegisteredTotal c a) d v) 0 u := by
  rw [(derivative_of_actual_fixed_direction c a u).fderiv,
    (derivative_of_actual_fixed_direction c a v).fderiv]
  exact ((reference_total_c2 c a).isSymmSndFDerivAt (by simp)) v u

private theorem eventually_find_differentiable {ψ : UVEndpoint→ℝ}
    (C : ContDiffAt ℝ 1 ψ 0) :
    ∀ᶠ z in 𝓝 (0:UVEndpoint), DifferentiableAt ℝ ψ z := by
  obtain ⟨_,⟨U,hU,H⟩,_⟩ := (contDiffAt_succ_iff_hasFDerivAt (n:=0)).1 (by simpa using C)
  have HU : ∀ᶠ z in 𝓝 (0:UVEndpoint), z∈U := hU
  exact HU.mono (fun z hz => (H z hz).differentiableAt)

private theorem actual_true_envelope (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ)
    (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (ST : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) :
    (fun z => fderiv ℝ (actualStationaryReduced c a ψ) z oldUVImpulse) =ᶠ[𝓝 (0:UVEndpoint)]
      (fun z => lengthDirectional (actualRegisteredTotal c a) (actualStationaryLift ψ z) oldUControl) := by
  obtain ⟨S,ho,h0,hS⟩ := actual_open_and_interior_common_neighborhood
  have L := (actual_lift_derivative (C.differentiableAt (by norm_num))).continuousAt
  have H : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualStationaryLift ψ z∈S := by
    have hS0 : ∀ᶠ d in 𝓝 (0:NorthLengthVariation), d∈S := ho.mem_nhds h0
    exact L.eventually (by simpa only [actual_lift_zero Z] using hS0)
  filter_upwards [H,ST,eventually_find_differentiable C] with z hz hs hd
  let s := actualStationaryLift ψ z
  have D := ((actual_registered_total_smooth 1 s (hS s hz).1 (hS s hz).2 c a).differentiableAt
    (by norm_num)).hasFDerivAt.comp z (actual_lift_derivative hd)
  have E : fderiv ℝ (actualStationaryReduced c a ψ) z =
      (fderiv ℝ (actualRegisteredTotal c a) s).comp
        (actualLengthSlice.comp ((ContinuousLinearMap.id ℝ UVEndpoint).prod (fderiv ℝ ψ z))) := D.fderiv
  rw [E]
  change fderiv ℝ (actualRegisteredTotal c a) s (actualLengthSlice (oldUVImpulse, fderiv ℝ ψ z oldUVImpulse))=_
  have hs' : fderiv ℝ (actualRegisteredTotal c a) s northPoleImpulse=0 := hs
  simp only [actual_length_slice_value,oldUVImpulse,one_smul,zero_smul,add_zero,map_add,map_smul,
    hs',smul_zero,lengthDirectional]
  rfl

def actualReducedUVMixed (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ (actualStationaryReduced c a ψ) z oldUVImpulse) 0 newUVImpulse

theorem actual_stationary_reduced_uv_mixed (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (ST : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) :
    actualReducedUVMixed c a ψ= -(actualPoleRowAtRef c 1*actualPoleRowAtRef c 2)/actualPoleRowAtRef c 0 := by
  let r := fderiv ℝ ψ 0 newUVImpulse
  let K := actualLengthSlice.comp ((ContinuousLinearMap.id ℝ UVEndpoint).prod (fderiv ℝ ψ 0))
  have Kval : K newUVImpulse=newVControl+r•northPoleImpulse := by
    change actualLengthSlice (newUVImpulse,r)=_
    simp [newUVImpulse]
  have D : HasFDerivAt (actualStationaryLift ψ) K 0 :=
    actual_lift_derivative (C.differentiableAt (by norm_num))
  have UU : HasFDerivAt (actualPoleMap c a)
      ((fderiv ℝ (fderiv ℝ (actualRegisteredTotal c a)) 0).flip northPoleImpulse)
      (actualStationaryLift ψ 0) := by
    rw [actual_lift_zero Z]
    exact derivative_of_actual_fixed_direction c a northPoleImpulse
  have U := UU.comp 0 D
  have W : (actualPoleMap c a ∘ actualStationaryLift ψ) =ᶠ[𝓝 (0:UVEndpoint)]
      (fun _ => (0:ℝ)) := ST
  have P := U.fderiv
  change fderiv ℝ (actualPoleMap c a ∘ actualStationaryLift ψ) 0 =
    (((fderiv ℝ (fderiv ℝ (actualRegisteredTotal c a)) 0).flip northPoleImpulse).comp K) at P
  have hZ : fderiv ℝ (fun _ : UVEndpoint => (0:ℝ)) 0=0 :=
    (hasFDerivAt_const (0:ℝ) (0:UVEndpoint)).fderiv
  rw [W.fderiv_eq,hZ] at P
  have U₂ := congrArg (fun L : UVEndpoint→L[ℝ] ℝ => L newUVImpulse) P
  simp only [zero_apply, comp_apply, Kval, map_add, map_smul, smul_eq_mul] at U₂
  have uu : (fderiv ℝ (fderiv ℝ (actualRegisteredTotal c a)) 0).flip northPoleImpulse northPoleImpulse =
      actualPoleRowAtRef c 0 :=
    (actual_fixed_direction_eval c a northPoleImpulse northPoleImpulse).trans (ref_uu c a)
  have uv : (fderiv ℝ (fderiv ℝ (actualRegisteredTotal c a)) 0).flip northPoleImpulse newVControl =
      actualPoleRowAtRef c 2 :=
    (actual_fixed_direction_eval c a northPoleImpulse newVControl).trans (actual_pole_map_derivs c a 2)
  rw [uu,uv] at U₂
  have R : r=-(actualPoleRowAtRef c 2)/actualPoleRowAtRef c 0 :=
    (eq_div_iff (actual_pole_row_nondegenerate c hc)).2 (by linarith)
  have XX : HasFDerivAt (fun d => lengthDirectional (actualRegisteredTotal c a) d oldUControl)
      ((fderiv ℝ (fderiv ℝ (actualRegisteredTotal c a)) 0).flip oldUControl)
      (actualStationaryLift ψ 0) := by
    rw [actual_lift_zero Z]
    exact derivative_of_actual_fixed_direction c a oldUControl
  have J := XX.comp 0 D
  unfold actualReducedUVMixed
  rw [(actual_true_envelope c a ψ Z C ST).fderiv_eq]
  have Y : fderiv ℝ (fun z => lengthDirectional (actualRegisteredTotal c a)
      (actualStationaryLift ψ z) oldUControl) 0 =
      (((fderiv ℝ (fderiv ℝ (actualRegisteredTotal c a)) 0).flip oldUControl).comp K) := J.fderiv
  rw [Y,comp_apply,Kval,map_add,map_smul]
  have raw : (fderiv ℝ (fderiv ℝ (actualRegisteredTotal c a)) 0).flip oldUControl newVControl=0 :=
    (actual_fixed_direction_eval c a oldUControl newVControl).trans (exact_actual_reference_raw_mixed_zero c a)
  have xu : (fderiv ℝ (fderiv ℝ (actualRegisteredTotal c a)) 0).flip oldUControl northPoleImpulse =
      actualPoleRowAtRef c 1 :=
    (actual_fixed_direction_eval c a oldUControl northPoleImpulse).trans
      ((actual_fixed_differential_symmetry c a oldUControl northPoleImpulse).trans
        (actual_pole_map_derivs c a 1))
  rw [raw,xu,zero_add,smul_eq_mul,R]
  ring

theorem actual_reference_stationary_schur_negative (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) :
    ∃ ψ : UVEndpoint→ℝ, ψ 0=0 ∧ ContDiffAt ℝ 1 ψ 0 ∧
      (∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) ∧
      (∀ᶠ w in 𝓝 (0:UVEndpoint×ℝ), actualSlicePole c a w=0 ↔ ψ w.1=w.2) ∧
      actualReducedUVMixed c a ψ= -(actualPoleRowAtRef c 1*actualPoleRowAtRef c 2)/actualPoleRowAtRef c 0 ∧
      actualReducedUVMixed c a ψ<0 := by
  obtain ⟨ψ,Z,C,S,U⟩ := actual_stationary_pole_section c a hc
  have E := actual_stationary_reduced_uv_mixed c a hc ψ Z C S
  have p : 0<√referenceCellVolumeSquare := Real.sqrt_pos.2 (by norm_num [referenceCellVolumeSquare])
  have A : actualPoleRowAtRef c 0<0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hc (by norm_num [referencePoleCoefficientRat])) p
  have B : actualPoleRowAtRef c 1<0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hc (by norm_num [referencePoleCoefficientRat])) p
  have D : 0<actualPoleRowAtRef c 2 := div_pos
    (mul_pos hc (by norm_num [referencePoleCoefficientRat])) p
  refine ⟨ψ,Z,C,S,U,E,?_⟩
  rw [E]
  exact div_neg_of_pos_of_neg (neg_pos.2 (mul_neg_of_neg_of_pos B D)) A

#print axioms actual_stationary_pole_section
#print axioms actual_stationary_reduced_uv_mixed
#print axioms actual_reference_stationary_schur_negative
end
end SAQG.Causal.FacetTransport
