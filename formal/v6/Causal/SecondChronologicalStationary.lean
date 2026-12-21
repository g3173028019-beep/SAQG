import Causal.SecondChronologicalCoordinates
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Genuine near-flat stationary pole reduction for the independent 2→3
registration, using the exact same V entrance readback as the preceding
move. Its raw crossed term comes from actual simplex support. -/
namespace SAQG.Causal.FacetTransport
open Filter ContinuousLinearMap
open scoped Topology
noncomputable section
set_option maxHeartbeats 2500000

abbrev secondPoleRow (c : ℝ) (k : Fin 3) := actualChronologicalPoleRow .second c k

theorem second_pole_row_nondegenerate (c : ℝ) (hc : 0<c) : secondPoleRow c 0≠0 := by
  have hN : (chronologicalPoleCoefficient .second 0:ℝ)≠0 := by norm_num [chronologicalPoleCoefficient]
  have hD : 0<√(chronVolumeSqRat .second:ℝ) := Real.sqrt_pos.2 (by norm_num [chronVolumeSqRat,chronNew,chronOld])
  exact div_ne_zero (mul_ne_zero hc.ne' hN) hD.ne'

def secondSlicePole (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    UVEndpoint×ℝ → ℝ := secondChronologicalPole c a ∘ secondChronologicalLinearSlice

private theorem reference_total_c2 (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    ContDiffAt ℝ 2 (secondChronologicalTotal c a) 0 := by
  obtain ⟨S,_,h0,H⟩ := second_chronological_neighborhood
  exact second_chronological_total_smooth 2 0 (H 0 h0).1 (H 0 h0).2 c a

private theorem directional_c1 {a : RegisteredOpenHinge→ℝ} {c : ℝ}
    (u : NorthLengthVariation) :
    ContDiffAt ℝ 1 (fun d => lengthDirectional (secondChronologicalTotal c a) d u) 0 :=
  ((reference_total_c2 c a).fderiv_right (by norm_num)).clm_apply contDiffAt_const

theorem second_slice_pole_c1 (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    ContDiffAt ℝ 1 (secondSlicePole c a) 0 := by
  have C : ContDiffAt ℝ 1 (secondChronologicalPole c a) (secondChronologicalLinearSlice 0) := by
    rw [map_zero]
    exact directional_c1 northPoleImpulse
  exact C.comp 0 secondChronologicalLinearSlice.contDiff.contDiffAt

private theorem actual_pole_map_derivs (c : ℝ) (a : RegisteredOpenHinge→ℝ) (k : Fin 3) :
    fderiv ℝ (secondChronologicalPole c a) 0 (chronControl .second k)=secondPoleRow c k :=
  second_chronological_pole_derivatives c a k

private theorem ref_uu (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    fderiv ℝ (secondChronologicalPole c a) 0 northPoleImpulse=secondPoleRow c 0 := by
  rw [← chron_control_zero .second]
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

theorem second_slice_pole_partial_invertible (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) :
    ((fderiv ℝ (secondSlicePole c a) 0).comp (.inr ℝ UVEndpoint ℝ)).IsInvertible := by
  apply real_linear_nonzero_invertible
  have J := (directional_c1 (c:=c) (a:=a) northPoleImpulse).differentiableAt (by norm_num)
  have J' : DifferentiableAt ℝ (secondChronologicalPole c a) (secondChronologicalLinearSlice 0) := by
    rw [map_zero]
    exact J
  have H := J'.hasFDerivAt.comp (0:UVEndpoint×ℝ) secondChronologicalLinearSlice.hasFDerivAt
  have E : fderiv ℝ (secondSlicePole c a) 0=(fderiv ℝ (secondChronologicalPole c a) 0).comp secondChronologicalLinearSlice := by
    have z : secondChronologicalLinearSlice 0=0 := map_zero _
    simpa only [secondSlicePole,secondChronologicalPole, z] using H.fderiv
  rw [E]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,
    second_chronological_linear_slice_value,Prod.fst_zero,Prod.snd_zero,zero_smul,zero_add,one_smul]
  rw [ref_uu]
  exact second_pole_row_nondegenerate c hc

theorem second_stationary_pole_section (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) :
    ∃ ψ : UVEndpoint→ℝ, ψ 0=0 ∧ ContDiffAt ℝ 1 ψ 0 ∧
      (∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c a (z,ψ z)=0) ∧
      (∀ᶠ w in 𝓝 (0:UVEndpoint×ℝ), secondSlicePole c a w=0 ↔ ψ w.1=w.2) := by
  have C := second_slice_pole_c1 c a
  have I := second_slice_pole_partial_invertible c a hc
  have n : (1 : WithTop ℕ∞)≠0 := by norm_num
  have Z : secondSlicePole c a 0=0 := by
    simp only [secondSlicePole,Function.comp_apply,map_zero]
    exact second_chronological_pole_stationary c a
  refine ⟨C.implicitFunction n I,C.implicitFunction_apply_self n I,C.contDiffAt_implicitFunction n I,?_,?_⟩
  · simpa only [Z,Prod.fst_zero] using C.eventually_apply_implicitFunction n I
  · simpa only [Z] using C.eventually_apply_eq_iff_implicitFunction n I

def secondStationaryLift (ψ : UVEndpoint→ℝ) (z : UVEndpoint) : NorthLengthVariation :=
  secondChronologicalLinearSlice (z,ψ z)
def secondStationaryReduced (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ) :
    UVEndpoint→ℝ := secondChronologicalTotal c a ∘ secondStationaryLift ψ

private theorem actual_lift_zero {ψ : UVEndpoint→ℝ} (Z : ψ 0=0) :
    secondStationaryLift ψ 0=0 := by
  simp [secondStationaryLift,Z]

private theorem actual_lift_derivative {ψ : UVEndpoint→ℝ} {z : UVEndpoint}
    (D : DifferentiableAt ℝ ψ z) :
    HasFDerivAt (secondStationaryLift ψ)
      (secondChronologicalLinearSlice.comp ((ContinuousLinearMap.id ℝ UVEndpoint).prod (fderiv ℝ ψ z))) z :=
  secondChronologicalLinearSlice.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk D.hasFDerivAt)

private theorem derivative_of_actual_fixed_direction
    (c : ℝ) (a : RegisteredOpenHinge→ℝ) (u : NorthLengthVariation) :
    HasFDerivAt (fun d => lengthDirectional (secondChronologicalTotal c a) d u)
      ((fderiv ℝ (fderiv ℝ (secondChronologicalTotal c a)) 0).flip u) 0 := by
  have C := ((reference_total_c2 c a).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  simpa only [lengthDirectional,comp_zero,zero_add] using
    C.hasFDerivAt.clm_apply (hasFDerivAt_const u (0:NorthLengthVariation))

private theorem actual_fixed_direction_eval (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (u v : NorthLengthVariation) :
    (fderiv ℝ (fderiv ℝ (secondChronologicalTotal c a)) 0).flip u v =
      lengthDirectional (fun d => lengthDirectional (secondChronologicalTotal c a) d u) 0 v :=
  congrArg (fun L : NorthLengthVariation→L[ℝ] ℝ => L v)
    (derivative_of_actual_fixed_direction c a u).fderiv.symm

private theorem actual_fixed_differential_symmetry (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (u v : NorthLengthVariation) :
    fderiv ℝ (fun d => lengthDirectional (secondChronologicalTotal c a) d u) 0 v =
    fderiv ℝ (fun d => lengthDirectional (secondChronologicalTotal c a) d v) 0 u := by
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
    (ST : ∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c a (z,ψ z)=0) :
    (fun z => fderiv ℝ (secondStationaryReduced c a ψ) z oldUVImpulse) =ᶠ[𝓝 (0:UVEndpoint)]
      (fun z => lengthDirectional (secondChronologicalTotal c a) (secondStationaryLift ψ z) secondOldControl) := by
  obtain ⟨S,ho,h0,hS⟩ := second_chronological_neighborhood
  have L := (actual_lift_derivative (C.differentiableAt (by norm_num))).continuousAt
  have H : ∀ᶠ z in 𝓝 (0:UVEndpoint), secondStationaryLift ψ z∈S := by
    have hS0 : ∀ᶠ d in 𝓝 (0:NorthLengthVariation), d∈S := ho.mem_nhds h0
    exact L.eventually (by simpa only [actual_lift_zero Z] using hS0)
  filter_upwards [H,ST,eventually_find_differentiable C] with z hz hs hd
  let s := secondStationaryLift ψ z
  have D := ((second_chronological_total_smooth 1 s (hS s hz).1 (hS s hz).2 c a).differentiableAt
    (by norm_num)).hasFDerivAt.comp z (actual_lift_derivative hd)
  have E : fderiv ℝ (secondStationaryReduced c a ψ) z =
      (fderiv ℝ (secondChronologicalTotal c a) s).comp
        (secondChronologicalLinearSlice.comp ((ContinuousLinearMap.id ℝ UVEndpoint).prod (fderiv ℝ ψ z))) := D.fderiv
  rw [E]
  change fderiv ℝ (secondChronologicalTotal c a) s (secondChronologicalLinearSlice (oldUVImpulse, fderiv ℝ ψ z oldUVImpulse))=_
  have hs' : fderiv ℝ (secondChronologicalTotal c a) s northPoleImpulse=0 := hs
  simp only [second_chronological_linear_slice_value,oldUVImpulse,one_smul,zero_smul,add_zero,map_add,map_smul,
    hs',smul_zero,lengthDirectional]
  rfl

def secondReducedUVMixed (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ (secondStationaryReduced c a ψ) z oldUVImpulse) 0 newUVImpulse

theorem second_stationary_reduced_uv_mixed (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (ST : ∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c a (z,ψ z)=0) :
    secondReducedUVMixed c a ψ= -(secondPoleRow c 1*secondPoleRow c 2)/secondPoleRow c 0 := by
  let r := fderiv ℝ ψ 0 newUVImpulse
  let K := secondChronologicalLinearSlice.comp ((ContinuousLinearMap.id ℝ UVEndpoint).prod (fderiv ℝ ψ 0))
  have Kval : K newUVImpulse=secondNewControl+r•northPoleImpulse := by
    change secondChronologicalLinearSlice (newUVImpulse,r)=_
    simp [newUVImpulse]
  have D : HasFDerivAt (secondStationaryLift ψ) K 0 :=
    actual_lift_derivative (C.differentiableAt (by norm_num))
  have UU : HasFDerivAt (secondChronologicalPole c a)
      ((fderiv ℝ (fderiv ℝ (secondChronologicalTotal c a)) 0).flip northPoleImpulse)
      (secondStationaryLift ψ 0) := by
    rw [actual_lift_zero Z]
    exact derivative_of_actual_fixed_direction c a northPoleImpulse
  have U := UU.comp 0 D
  have W : (secondChronologicalPole c a ∘ secondStationaryLift ψ) =ᶠ[𝓝 (0:UVEndpoint)]
      (fun _ => (0:ℝ)) := ST
  have P := U.fderiv
  change fderiv ℝ (secondChronologicalPole c a ∘ secondStationaryLift ψ) 0 =
    (((fderiv ℝ (fderiv ℝ (secondChronologicalTotal c a)) 0).flip northPoleImpulse).comp K) at P
  have hZ : fderiv ℝ (fun _ : UVEndpoint => (0:ℝ)) 0=0 :=
    (hasFDerivAt_const (0:ℝ) (0:UVEndpoint)).fderiv
  rw [W.fderiv_eq,hZ] at P
  have U₂ := congrArg (fun L : UVEndpoint→L[ℝ] ℝ => L newUVImpulse) P
  simp only [zero_apply, comp_apply, Kval, map_add, map_smul, smul_eq_mul] at U₂
  have uu : (fderiv ℝ (fderiv ℝ (secondChronologicalTotal c a)) 0).flip northPoleImpulse northPoleImpulse =
      secondPoleRow c 0 :=
    (actual_fixed_direction_eval c a northPoleImpulse northPoleImpulse).trans (ref_uu c a)
  have uv : (fderiv ℝ (fderiv ℝ (secondChronologicalTotal c a)) 0).flip northPoleImpulse secondNewControl =
      secondPoleRow c 2 :=
    (actual_fixed_direction_eval c a northPoleImpulse secondNewControl).trans (actual_pole_map_derivs c a 2)
  rw [uu,uv] at U₂
  have R : r=-(secondPoleRow c 2)/secondPoleRow c 0 :=
    (eq_div_iff (second_pole_row_nondegenerate c hc)).2 (by linarith)
  have XX : HasFDerivAt (fun d => lengthDirectional (secondChronologicalTotal c a) d secondOldControl)
      ((fderiv ℝ (fderiv ℝ (secondChronologicalTotal c a)) 0).flip secondOldControl)
      (secondStationaryLift ψ 0) := by
    rw [actual_lift_zero Z]
    exact derivative_of_actual_fixed_direction c a secondOldControl
  have J := XX.comp 0 D
  unfold secondReducedUVMixed
  rw [(actual_true_envelope c a ψ Z C ST).fderiv_eq]
  have Y : fderiv ℝ (fun z => lengthDirectional (secondChronologicalTotal c a)
      (secondStationaryLift ψ z) secondOldControl) 0 =
      (((fderiv ℝ (fderiv ℝ (secondChronologicalTotal c a)) 0).flip secondOldControl).comp K) := J.fderiv
  rw [Y,comp_apply,Kval,map_add,map_smul]
  have raw : (fderiv ℝ (fderiv ℝ (secondChronologicalTotal c a)) 0).flip secondOldControl secondNewControl=0 :=
    (actual_fixed_direction_eval c a secondOldControl secondNewControl).trans (second_chronological_raw_mixed_zero c a)
  have xu : (fderiv ℝ (fderiv ℝ (secondChronologicalTotal c a)) 0).flip secondOldControl northPoleImpulse =
      secondPoleRow c 1 :=
    (actual_fixed_direction_eval c a secondOldControl northPoleImpulse).trans
      ((actual_fixed_differential_symmetry c a secondOldControl northPoleImpulse).trans
        (actual_pole_map_derivs c a 1))
  rw [raw,xu,zero_add,smul_eq_mul,R]
  ring

theorem second_reference_stationary_schur_negative (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) :
    ∃ ψ : UVEndpoint→ℝ, ψ 0=0 ∧ ContDiffAt ℝ 1 ψ 0 ∧
      (∀ᶠ z in 𝓝 (0:UVEndpoint), secondSlicePole c a (z,ψ z)=0) ∧
      (∀ᶠ w in 𝓝 (0:UVEndpoint×ℝ), secondSlicePole c a w=0 ↔ ψ w.1=w.2) ∧
      secondReducedUVMixed c a ψ= -(secondPoleRow c 1*secondPoleRow c 2)/secondPoleRow c 0 ∧
      secondReducedUVMixed c a ψ<0 := by
  obtain ⟨ψ,Z,C,S,U⟩ := second_stationary_pole_section c a hc
  have E := second_stationary_reduced_uv_mixed c a hc ψ Z C S
  have p : 0<√(chronVolumeSqRat .second:ℝ) := Real.sqrt_pos.2 (by norm_num [chronVolumeSqRat,chronNew,chronOld])
  have A : secondPoleRow c 0<0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hc (by norm_num [chronologicalPoleCoefficient])) p
  have B : secondPoleRow c 1<0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hc (by norm_num [chronologicalPoleCoefficient])) p
  have D : 0<secondPoleRow c 2 := div_pos
    (mul_pos hc (by norm_num [chronologicalPoleCoefficient])) p
  refine ⟨ψ,Z,C,S,U,E,?_⟩
  rw [E]
  exact div_neg_of_pos_of_neg (neg_pos.2 (mul_neg_of_neg_of_pos B D)) A

#print axioms second_stationary_pole_section
#print axioms second_stationary_reduced_uv_mixed
#print axioms second_reference_stationary_schur_negative
end
end SAQG.Causal.FacetTransport
