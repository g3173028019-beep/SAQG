import Causal.Section12PerturbedDefectJet
import Causal.ActualMiddleActionWard
/-! Differentiate the exact all-length Schlaefli area row on arbitrary
non-axial branch backgrounds. The five inner forces and probe localization
are independent of the neighboring step. -/
namespace SAQG.Causal.FacetTransport
open Filter Matrix
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 540000
private def tiltExteriorTags : RegisteredOpenHinge ≃ ShellEdge ⊕ (ShellEdge ⊕ (Bool×Fin 3)) where
  toFun
    | .old e => .inl e
    | .new e => .inr (.inl e)
    | .side b k => .inr (.inr (b,k))
  invFun
    | .inl e => .old e
    | .inr (.inl e) => .new e
    | .inr (.inr (b,k)) => .side b k
  left_inv := by intro h; cases h <;> rfl
  right_inv := by
    intro h
    rcases h with h | h
    · rfl
    · rcases h with h | ⟨b,k⟩ <;> rfl

private theorem tilt_sum_open_hinges_by_caps (f : RegisteredOpenHinge→ℝ) :
    (∑ h : RegisteredOpenHinge, f h)=(∑ e : ShellEdge, f (.old e))+
      ((∑ e : ShellEdge, f (.new e))+(∑ s : Bool×Fin 3, f (.side s.1 s.2))) := by
  have J := Fintype.sum_equiv tiltExteriorTags f (fun z => f (tiltExteriorTags.symm z))
    (fun z => (congrArg f (tiltExteriorTags.symm_apply_apply z)).symm)
  simpa only [Fintype.sum_sum_type,tiltExteriorTags,Equiv.coe_fn_symm_mk] using J

private theorem tilt_exterior_area_probe_zero (d p : NorthLengthVariation) (h : RegisteredOpenHinge)
    (B : ExteriorBranchAt d)
    (I : northLengthChange p h.base (.shell h.edge.first)=0)
    (J : northLengthChange p h.base (.shell h.edge.second)=0) :
    lengthDirectional (fun q => registeredExteriorArea q h) d p=0 := by
  have G := actual_length_directional_derivative (fun q => registeredExteriorArea q h) d p
    ((actual_exterior_area_smooth 1 d h (B h).1).differentiableAt (by norm_num))
  have E (t : ℝ) : registeredExteriorArea (northLine d p t) h=registeredExteriorArea d h := by
    unfold registeredExteriorArea
    rw [reference_length_line_value d p h.base (.shell h.edge.first) t,
      reference_length_line_value d p h.base (.shell h.edge.second) t,I,J,
      reference_length_line_value d p (.shell h.edge.first) (.shell h.edge.second) t]
    simp only [northLengthChange,mul_zero,add_zero]
  exact G.unique ((hasDerivAt_const (0:ℝ) (registeredExteriorArea d h)).congr_of_eventuallyEq (Eventually.of_forall E))

private theorem tilt_area_row_supported_on_cap
    (S : Set NorthLengthVariation) (ho : IsOpen S)
    (H : ∀ d∈S, ClosedBranchAt d∧ExteriorBranchAt d)
    (d p : NorthLengthVariation) (hd : d∈S) (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (side : Bool) (P : oppositeCapFixedProbe side p) :
    lengthDirectional (actualRegisteredTotal c a) d p =
    c*(closedAreaProbeRow d p+capAreaProbeRow a d p side) := by
  have G := actual_registered_action_all_length_area_row S ho H d p hd c a
  rw [G,Fintype.sum_sum_type]
  apply congrArg (fun z : ℝ => c*z)
  change closedAreaProbeRow d p+(∑ h : RegisteredOpenHinge,
    lengthDirectional (fun q => registeredExteriorArea q h) d p*registeredExteriorTurn a d h)=_
  apply congrArg (fun z : ℝ => closedAreaProbeRow d p+z)
  rw [tilt_sum_open_hinges_by_caps]
  have Z (b : Bool) (k : Fin 3) :
      lengthDirectional (fun q => registeredExteriorArea q (.side b k)) d p=0 :=
    tilt_exterior_area_probe_zero d p (.side b k) (H d hd).2 rfl rfl
  simp only [Z,zero_mul,Finset.sum_const_zero,add_zero]
  cases side
  · have R (e : ShellEdge) : lengthDirectional (fun q => registeredExteriorArea q (.new e)) d p=0 :=
      tilt_exterior_area_probe_zero d p (.new e) (H d hd).2 (P _) (P _)
    simp only [R,zero_mul,Finset.sum_const_zero,add_zero,capAreaProbeRow,middleWardCap,Bool.false_eq_true,↓reduceIte]
  · have L (e : ShellEdge) : lengthDirectional (fun q => registeredExteriorArea q (.old e)) d p=0 :=
      tilt_exterior_area_probe_zero d p (.old e) (H d hd).2 (P _) (P _)
    simp only [L,zero_mul,Finset.sum_const_zero,zero_add,capAreaProbeRow,middleWardCap,↓reduceIte]

namespace TiltStep

theorem closed_probe_row_zero_jet (D : TiltStep) (C : ClosedBranchAt D.table) (B : ExteriorBranchAt D.table) (F : ∀ i,closedDefect D.table i=0) (P : ∀ b,D.polarOriented b 0) (E : ∀ h,D.eqOriented h 0) (p : NorthLengthVariation) :
    HasDerivAt (fun t => closedAreaProbeRow (D.frozen t) p) 0 0 := by
  let d := D.table
  have h (i : ClosedHingeIndex) : HasDerivAt (fun t => lengthDirectional (fun q => closedArea q i) (D.frozen t) p*
      closedDefect (D.frozen t) i) 0 0 := by
    let w := fun t => lengthDirectional (fun q => closedArea q i) (D.frozen t) p
    let E₀ := fun t => closedDefect (D.frozen t) i
    have N := (actual_closed_area_smooth 2 d C i).fderiv_right (m:=1) (by norm_num)
    have L := (N.clm_apply (contDiffAt_const (c:=p))).differentiableAt (by norm_num)
    have zero : D.frozen 0=d := north_line_zero _ _
    rw [← zero] at L
    have V : DifferentiableAt ℝ D.frozen 0 := (north_line_smooth 1 _ _).differentiable (by norm_num) 0
    have Q : DifferentiableAt ℝ w 0 := L.comp 0 V
    have K : E₀ 0=0 := by simpa only [E₀,frozen,north_line_zero] using F i
    have K' : HasDerivAt E₀ 0 0 := D.frozen_all_five_closed_defect_jets_zero C B P E i
    have M := Q.hasDerivAt.mul K'
    change HasDerivAt (w*E₀) 0 0
    simpa only [K,mul_zero,add_zero] using M
  have J := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => h i)
  simpa only [closedAreaProbeRow,Finset.sum_const_zero] using J

theorem actual_area_probe_row_near_frozen
    (D : TiltStep) (C : ClosedBranchAt D.table) (B : ExteriorBranchAt D.table) (p : NorthLengthVariation) (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (side : Bool) (P : oppositeCapFixedProbe side p) :
    (fun t => lengthDirectional (actualRegisteredTotal c a) (D.frozen t) p)=ᶠ[𝓝 0]
      fun t => c*(closedAreaProbeRow (D.frozen t) p+capAreaProbeRow a (D.frozen t) p side) := by
  let d := D.table
  obtain ⟨S,ho,hd,H⟩ := actual_strict_length_branches_open_at d C B
  have hd' : D.frozen 0∈S := by simpa only [frozen,north_line_zero,d] using hd
  have E : ∀ᶠ t in 𝓝 (0:ℝ), D.frozen t∈S :=
    (north_line_smooth 1 _ _).continuous.continuousAt.eventually (ho.mem_nhds hd')
  filter_upwards [E] with t ht
  exact tilt_area_row_supported_on_cap S ho H (D.frozen t) p ht c a side P

theorem actual_anchored_probe_row_along_frozen
    (D : TiltStep) (C : ClosedBranchAt D.table) (B : ExteriorBranchAt D.table) (p : NorthLengthVariation) (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    HasDerivAt (fun t => lengthDirectional (actualRegisteredTotal c a) (D.frozen t) p)
      (actualHeightHessian c a (D.table)
        (D.variation) p) 0 := by
  let d := D.table
  let v := D.variation
  have S := ((actual_registered_total_smooth 2 d C B c a).fderiv_right (m:=1) (by norm_num)).clm_apply
    (contDiffAt_const (c:=p))
  have J := actual_length_directional_derivative
    (fun q => lengthDirectional (actualRegisteredTotal c a) q p) d v (S.differentiableAt (by norm_num))
  change HasDerivAt (fun t => lengthDirectional (actualRegisteredTotal c a) (northLine d v t) p)
    (actualHeightHessian c a d v p) 0
  rw [actual_height_hessian_reads_directional c a d C B v p]
  exact J


theorem actual_anchored_pole_hessian_flat_zero
    (D : TiltStep) (C : ClosedBranchAt D.table) (B : ExteriorBranchAt D.table) (F : ∀ i,closedDefect D.table i=0) (P : ∀ b,D.polarOriented b 0) (J : ∀ h,D.eqOriented h 0) (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    actualHeightHessian c a (D.table)
      (D.variation) northPoleImpulse=0 := by
  have O (i : Link) : northLengthChange northPoleImpulse .old (.shell i)=0 := by
    cases i <;> simp [northLengthChange,northPoleImpulse,oldLengthSlot]
  have N (i : Link) : northLengthChange northPoleImpulse .new (.shell i)=0 := by
    cases i <;> simp [northLengthChange,northPoleImpulse,newLengthSlot]
  have L := D.actual_anchored_probe_row_along_frozen C B northPoleImpulse c a
  have E := D.actual_area_probe_row_near_frozen C B northPoleImpulse c a true O
  have C := D.closed_probe_row_zero_jet C B F P J northPoleImpulse
  have B0 : ExteriorBranchAt (D.frozen 0) := by
    simpa only [frozen,north_line_zero] using B
  have H : ∀ᶠ t in 𝓝 (0:ℝ), ExteriorBranchAt (D.frozen t) :=
    (north_line_smooth 1 _ _).continuous.continuousAt.eventually (actual_exterior_strict_branch_eventually _ B0)
  have E0 : (fun t => lengthDirectional (actualRegisteredTotal c a) (D.frozen t) northPoleImpulse)=ᶠ[𝓝 0]
      (fun t => c*closedAreaProbeRow (D.frozen t) northPoleImpulse) := by
    filter_upwards [E,H] with t E H
    rw [E]
    have Z (e : ShellEdge) :
        lengthDirectional (fun q => registeredExteriorArea q (.new e)) (D.frozen t) northPoleImpulse=0 :=
      tilt_exterior_area_probe_zero (D.frozen t) northPoleImpulse (.new e) H (N _) (N _)
    simp only [capAreaProbeRow,middleWardCap,↓reduceIte,Z,zero_mul,Finset.sum_const_zero,add_zero]
  have D0 := (C.const_mul c).congr_of_eventuallyEq E0
  simpa only [mul_zero] using L.unique D0

end TiltStep


#print axioms TiltStep.closed_probe_row_zero_jet
#print axioms TiltStep.actual_anchored_probe_row_along_frozen
#print axioms TiltStep.actual_anchored_pole_hessian_flat_zero
end
end SAQG.Causal.FacetTransport
