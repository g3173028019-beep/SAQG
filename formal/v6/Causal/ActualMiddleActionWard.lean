import Causal.ActualAllLengthSchlafli
import Causal.ActualMiddleBoundaryWard
import Causal.ActualFlatClosedStarJets
import Causal.ActualStrictLengthNeighborhood

/-! Middle stationarity of the actual anchored action Hessians.
This uses both independently checked geometric sectors: all five
closed-star flat jets and the nine middle boundary force sums. The
end-cut probes have the same middle legs; no mixed gauge entry or
neighbor-independent endpoint phase is assumed. -/
namespace SAQG.Causal.FacetTransport
open Filter Matrix
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 480000

def middleWardCap (right : Bool) (e : ShellEdge) : RegisteredOpenHinge :=
  if right then .new e else .old e

def oppositeCapFixedProbe (right : Bool) (p : NorthLengthVariation) : Prop :=
  ∀ i : Link, northLengthChange p (if right then .old else .new) (.shell i)=0

def closedAreaProbeRow (d p : NorthLengthVariation) : ℝ :=
  ∑ i : ClosedHingeIndex, lengthDirectional (fun q => closedArea q i) d p*closedDefect d i

def capAreaProbeRow (a : RegisteredOpenHinge→ℝ) (d p : NorthLengthVariation) (side : Bool) : ℝ :=
  ∑ e : ShellEdge, lengthDirectional (fun q => registeredExteriorArea q (middleWardCap side e)) d p*
    registeredExteriorTurn a d (middleWardCap side e)

private def exteriorTags : RegisteredOpenHinge ≃ ShellEdge ⊕ (ShellEdge ⊕ (Bool×Fin 3)) where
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

private theorem sum_open_hinges_by_caps (f : RegisteredOpenHinge→ℝ) :
    (∑ h : RegisteredOpenHinge, f h)=(∑ e : ShellEdge, f (.old e))+
      ((∑ e : ShellEdge, f (.new e))+(∑ s : Bool×Fin 3, f (.side s.1 s.2))) := by
  have J := Fintype.sum_equiv exteriorTags f (fun z => f (exteriorTags.symm z))
    (fun z => (congrArg f (exteriorTags.symm_apply_apply z)).symm)
  simpa only [Fintype.sum_sum_type,exteriorTags,Equiv.coe_fn_symm_mk] using J

private theorem exterior_area_probe_zero (d p : NorthLengthVariation) (h : RegisteredOpenHinge)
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

private theorem actual_area_row_supported_on_cap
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
  rw [sum_open_hinges_by_caps]
  have Z (b : Bool) (k : Fin 3) :
      lengthDirectional (fun q => registeredExteriorArea q (.side b k)) d p=0 :=
    exterior_area_probe_zero d p (.side b k) (H d hd).2 rfl rfl
  simp only [Z,zero_mul,Finset.sum_const_zero,add_zero]
  cases side
  · have R (e : ShellEdge) : lengthDirectional (fun q => registeredExteriorArea q (.new e)) d p=0 :=
      exterior_area_probe_zero d p (.new e) (H d hd).2 (P _) (P _)
    simp only [R,zero_mul,Finset.sum_const_zero,add_zero,capAreaProbeRow,middleWardCap,Bool.false_eq_true,↓reduceIte]
  · have L (e : ShellEdge) : lengthDirectional (fun q => registeredExteriorArea q (.old e)) d p=0 :=
      exterior_area_probe_zero d p (.old e) (H d hd).2 (P _) (P _)
    simp only [L,zero_mul,Finset.sum_const_zero,zero_add,capAreaProbeRow,middleWardCap,↓reduceIte]

namespace ActualFlatClosedStep

private theorem closed_probe_row_zero_jet (D : ActualFlatClosedStep) (A : 1≤D.lo) (W : D.lo<D.hi)
    (B : D.hi≤3) (p : NorthLengthVariation) :
    HasDerivAt (fun t => closedAreaProbeRow (D.frozen t) p) 0 0 := by
  let d := heightRegistration D.lo D.hi
  have C := actual_all_height_closed_branch W
  have h (i : ClosedHingeIndex) : HasDerivAt (fun t => lengthDirectional (fun q => closedArea q i) (D.frozen t) p*
      closedDefect (D.frozen t) i) 0 0 := by
    let w := fun t => lengthDirectional (fun q => closedArea q i) (D.frozen t) p
    let E := fun t => closedDefect (D.frozen t) i
    have N := (actual_closed_area_smooth 2 d C i).fderiv_right (m:=1) (by norm_num)
    have L := (N.clm_apply (contDiffAt_const (c:=p))).differentiableAt (by norm_num)
    have zero : D.frozen 0=d := north_line_zero _ _
    rw [← zero] at L
    have V : DifferentiableAt ℝ D.frozen 0 := (north_line_smooth 1 _ _).differentiable (by norm_num) 0
    have Q : DifferentiableAt ℝ w 0 := L.comp 0 V
    have K : E 0=0 := by simpa only [E,frozen,north_line_zero] using actual_all_height_closed_defects_zero W i
    have K' : HasDerivAt E 0 0 := D.frozen_all_five_closed_defect_jets_zero A W B i
    have M := Q.hasDerivAt.mul K'
    change HasDerivAt (w*E) 0 0
    simpa only [K,mul_zero,add_zero] using M
  have J := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => h i)
  simpa only [closedAreaProbeRow,Finset.sum_const_zero] using J

private theorem actual_area_probe_row_near_frozen
    (D : ActualFlatClosedStep) (A : 1≤D.lo) (W : D.lo<D.hi)
    (B : D.hi≤3) (p : NorthLengthVariation) (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (side : Bool) (P : oppositeCapFixedProbe side p) :
    (fun t => lengthDirectional (actualRegisteredTotal c a) (D.frozen t) p)=ᶠ[𝓝 0]
      fun t => c*(closedAreaProbeRow (D.frozen t) p+capAreaProbeRow a (D.frozen t) p side) := by
  let d := heightRegistration D.lo D.hi
  obtain ⟨S,ho,hd,H⟩ := actual_strict_length_branches_open_at d (actual_all_height_closed_branch W)
    (actual_all_height_exterior_branch A W B)
  have hd' : D.frozen 0∈S := by simpa only [frozen,north_line_zero,d] using hd
  have E : ∀ᶠ t in 𝓝 (0:ℝ), D.frozen t∈S :=
    (north_line_smooth 1 _ _).continuous.continuousAt.eventually (ho.mem_nhds hd')
  filter_upwards [E] with t ht
  exact actual_area_row_supported_on_cap S ho H (D.frozen t) p ht c a side P

theorem actual_anchored_probe_row_along_frozen
    (D : ActualFlatClosedStep) (A : 1≤D.lo) (W : D.lo<D.hi)
    (B : D.hi≤3) (p : NorthLengthVariation) (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    HasDerivAt (fun t => lengthDirectional (actualRegisteredTotal c a) (D.frozen t) p)
      (actualHeightHessian c a (heightRegistration D.lo D.hi)
        (actualFlatMiddleVariation D.lo D.hi D.Q D.zlo D.zhi) p) 0 := by
  let d := heightRegistration D.lo D.hi
  let v := actualFlatMiddleVariation D.lo D.hi D.Q D.zlo D.zhi
  have C := actual_all_height_closed_branch W
  have E := actual_all_height_exterior_branch A W B
  have S := ((actual_registered_total_smooth 2 d C E c a).fderiv_right (m:=1) (by norm_num)).clm_apply
    (contDiffAt_const (c:=p))
  have J := actual_length_directional_derivative
    (fun q => lengthDirectional (actualRegisteredTotal c a) q p) d v (S.differentiableAt (by norm_num))
  change HasDerivAt (fun t => lengthDirectional (actualRegisteredTotal c a) (northLine d v t) p)
    (actualHeightHessian c a d v p) 0
  rw [actual_height_hessian_reads_directional c a d C E v p]
  exact J


theorem actual_anchored_pole_hessian_flat_zero
    (D : ActualFlatClosedStep) (A : 1≤D.lo) (W : D.lo<D.hi)
    (B : D.hi≤3) (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    actualHeightHessian c a (heightRegistration D.lo D.hi)
      (actualFlatMiddleVariation D.lo D.hi D.Q D.zlo D.zhi) northPoleImpulse=0 := by
  have O (i : Link) : northLengthChange northPoleImpulse .old (.shell i)=0 := by
    cases i <;> simp [northLengthChange,northPoleImpulse,oldLengthSlot]
  have N (i : Link) : northLengthChange northPoleImpulse .new (.shell i)=0 := by
    cases i <;> simp [northLengthChange,northPoleImpulse,newLengthSlot]
  have L := D.actual_anchored_probe_row_along_frozen A W B northPoleImpulse c a
  have E := D.actual_area_probe_row_near_frozen A W B northPoleImpulse c a true O
  have C := D.closed_probe_row_zero_jet A W B northPoleImpulse
  have B0 : ExteriorBranchAt (D.frozen 0) := by
    simpa only [frozen,north_line_zero] using actual_all_height_exterior_branch A W B
  have H : ∀ᶠ t in 𝓝 (0:ℝ), ExteriorBranchAt (D.frozen t) :=
    (north_line_smooth 1 _ _).continuous.continuousAt.eventually (actual_exterior_strict_branch_eventually _ B0)
  have E0 : (fun t => lengthDirectional (actualRegisteredTotal c a) (D.frozen t) northPoleImpulse)=ᶠ[𝓝 0]
      (fun t => c*closedAreaProbeRow (D.frozen t) northPoleImpulse) := by
    filter_upwards [E,H] with t E H
    rw [E]
    have Z (e : ShellEdge) :
        lengthDirectional (fun q => registeredExteriorArea q (.new e)) (D.frozen t) northPoleImpulse=0 :=
      exterior_area_probe_zero (D.frozen t) northPoleImpulse (.new e) H (N _) (N _)
    simp only [capAreaProbeRow,middleWardCap,↓reduceIte,Z,zero_mul,Finset.sum_const_zero,add_zero]
  have D0 := (C.const_mul c).congr_of_eventuallyEq E0
  simpa only [mul_zero] using L.unique D0

end ActualFlatClosedStep

theorem actual_middle_glued_hessian_is_stationary {x m y : ℝ}
    (X : 1≤x) (W : x<m) (V : m<y) (Y : y≤3) (Q c : ℝ)
    (u v w : TipDirections) (α β : RegisteredOpenHinge→ℝ)
    (A : ∀ e, α (.new e)+β (.old e)=0)
    (p q : NorthLengthVariation) (P : oppositeCapFixedProbe true p) (R : oppositeCapFixedProbe false q)
    (K : ∀ i, northLengthChange p .new (.shell i)=northLengthChange q .old (.shell i)) :
    actualHeightHessian c α (heightRegistration x m) (actualFlatMiddleVariation x m Q u v) p+
    actualHeightHessian c β (heightRegistration m y) (actualFlatMiddleVariation m y Q v w) q=0 := by
  let D : ActualFlatClosedStep := ⟨x,m,Q,u,v⟩
  let E : ActualFlatClosedStep := ⟨m,y,Q,v,w⟩
  have X' : 1≤m := X.trans W.le
  have Y' : m≤3 := V.le.trans Y
  have J₁ := D.actual_anchored_probe_row_along_frozen X W Y' p c α
  have J₂ := E.actual_anchored_probe_row_along_frozen X' V Y q c β
  have K₁ := D.actual_area_probe_row_near_frozen X W Y' p c α true P
  have K₂ := E.actual_area_probe_row_near_frozen X' V Y q c β false R
  have C₁ := D.closed_probe_row_zero_jet X W Y' p
  have C₂ := E.closed_probe_row_zero_jet X' V Y q
  have M := actual_middle_all_area_force_first_derivative X W V Y Q u v w p q K α β A
  have M' : HasDerivAt (fun t => capAreaProbeRow α (D.frozen t) p true+
      capAreaProbeRow β (E.frozen t) q false) 0 0 := by
    unfold capAreaProbeRow middleWardCap
    simp only [↓reduceIte, ← Finset.sum_add_distrib]
    exact M
  have G : HasDerivAt (fun t => c*((closedAreaProbeRow (D.frozen t) p+closedAreaProbeRow (E.frozen t) q)+
        (capAreaProbeRow α (D.frozen t) p true+capAreaProbeRow β (E.frozen t) q false))) 0 0 := by
    let k := fun t => closedAreaProbeRow (D.frozen t) p
    let l := fun t => closedAreaProbeRow (E.frozen t) q
    let m := fun t => capAreaProbeRow α (D.frozen t) p true+capAreaProbeRow β (E.frozen t) q false
    change HasDerivAt (fun t => c*((k+l)+m) t) 0 0
    simpa only [add_zero,mul_zero] using (((C₁.add C₂).add M').const_mul c)
  have F : (fun t => lengthDirectional (actualRegisteredTotal c α) (D.frozen t) p+
      lengthDirectional (actualRegisteredTotal c β) (E.frozen t) q)=ᶠ[𝓝 0]
    (fun t => c*((closedAreaProbeRow (D.frozen t) p+closedAreaProbeRow (E.frozen t) q)+
        (capAreaProbeRow α (D.frozen t) p true+capAreaProbeRow β (E.frozen t) q false))) := by
    filter_upwards [K₁,K₂] with t K₁ K₂
    rw [K₁,K₂]
    ring
  exact (J₁.add J₂).unique (G.congr_of_eventuallyEq F)

#print axioms ActualFlatClosedStep.actual_anchored_probe_row_along_frozen
#print axioms actual_middle_glued_hessian_is_stationary
#print axioms ActualFlatClosedStep.actual_anchored_pole_hessian_flat_zero
end
end SAQG.Causal.FacetTransport
