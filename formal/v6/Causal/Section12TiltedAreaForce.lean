import Causal.Section12TiltedBoundaryJet
import Causal.ActualMiddleBoundaryWard
/-! The actual two-step, area-weighted middle response for arbitrary tilted
tip data, with no assumption on a reduced Hessian. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 580000
def sidesShare (D E : TiltStep) := D.hi=E.lo ∧ D.zhi=E.zlo ∧ D.uhi=E.ulo ∧ D.Q=E.Q

theorem matching_frozen_legs {D E : TiltStep} (M : sidesShare D E) (i : Link) (t : ℝ) :
    referenceVaried (D.frozen t) .new (.shell i)=referenceVaried (E.frozen t) .old (.shell i) := by
  have J : (fun t=>D.sq t .new (.shell i))=fun t=>E.sq t .old (.shell i) := by
    funext k
    simp only [TiltStep.sq,TiltStep.point,M.1,M.2.1,M.2.2.1,M.2.2.2]
  have K:=congrFun J 0
  rw [D.sq_zero,E.sq_zero] at K
  unfold TiltStep.frozen
  rw [reference_length_line_value,reference_length_line_value,D.variation_reads,E.variation_reads,J,K]

theorem matching_cap_weight {D E : TiltStep} (M : sidesShare D E) (DL : ExteriorBranchAt D.table) (ER : ExteriorBranchAt E.table)
    (p q : NorthLengthVariation) (P : ∀ i,northLengthChange p .new (.shell i)=northLengthChange q .old (.shell i)) (e : ShellEdge) :
    ∀ᶠ t in 𝓝 (0:ℝ),lengthDirectional (fun d=>registeredExteriorArea d (.new e)) (D.frozen t) p=
      lengthDirectional (fun d=>registeredExteriorArea d (.old e)) (E.frozen t) q := by
  have Lt : 0<registeredExteriorTangentDet (D.frozen 0) (.new e) := by simpa only [TiltStep.frozen,north_line_zero] using (DL (.new e)).1
  have Rt : 0<registeredExteriorTangentDet (E.frozen 0) (.old e) := by simpa only [TiltStep.frozen,north_line_zero] using (ER (.old e)).1
  have C₁ := (actual_exterior_tangent_smooth 1 (.new e)).continuous.comp (north_line_smooth 1 D.table D.variation).continuous
  have C₂ := (actual_exterior_tangent_smooth 1 (.old e)).continuous.comp (north_line_smooth 1 E.table E.variation).continuous
  filter_upwards [C₁.continuousAt.eventually (eventually_gt_nhds Lt),C₂.continuousAt.eventually (eventually_gt_nhds Rt)] with t l r
  have J₁ := actual_length_directional_derivative (fun d=>registeredExteriorArea d (.new e)) (D.frozen t) p
    ((actual_exterior_area_smooth 1 _ (.new e) l).differentiableAt (by norm_num))
  have J₂ := actual_length_directional_derivative (fun d=>registeredExteriorArea d (.old e)) (E.frozen t) q
    ((actual_exterior_area_smooth 1 _ (.old e) r).differentiableAt (by norm_num))
  have J : (fun k=>registeredExteriorArea (northLine (D.frozen t) p k) (.new e))=fun k=>registeredExteriorArea (northLine (E.frozen t) q k) (.old e) := by
    funext k
    unfold registeredExteriorArea
    simp only [RegisteredOpenHinge.base,RegisteredOpenHinge.edge]
    have L (i : Link) : referenceVaried (northLine (D.frozen t) p k) .new (.shell i)=referenceVaried (northLine (E.frozen t) q k) .old (.shell i) := by
      rw [reference_length_line_value,reference_length_line_value,P,matching_frozen_legs M]
    rw [L e.first,L e.second,varying_fixes_shell,varying_fixes_shell]
  rw [J] at J₁;exact J₁.unique J₂

theorem matching_cap_area_force {D E : TiltStep} (M : sidesShare D E) (DL : ExteriorBranchAt D.table) (ER : ExteriorBranchAt E.table)
    (p q : NorthLengthVariation) (P : ∀ i,northLengthChange p .new (.shell i)=northLengthChange q .old (.shell i)) (e : ShellEdge)
    (α β : RegisteredOpenHinge→ℝ) (A : ∀ᶠ t in 𝓝 (0:ℝ),middleFlatRegisteredTurn (D.sq t) α (.new e)+middleFlatRegisteredTurn (E.sq t) β (.old e)=0) :
    HasDerivAt (fun t=>lengthDirectional (fun d=>registeredExteriorArea d (.new e)) (D.frozen t) p*registeredExteriorTurn α (D.frozen t) (.new e)+
      lengthDirectional (fun d=>registeredExteriorArea d (.old e)) (E.frozen t) q*registeredExteriorTurn β (E.frozen t) (.old e)) 0 0 := by
  let w:=fun t=>lengthDirectional (fun d=>registeredExteriorArea d (.new e)) (D.frozen t) p
  let θ:=fun t=>registeredExteriorTurn α (D.frozen t) (.new e)+registeredExteriorTurn β (E.frozen t) (.old e)
  have F : D.frozen 0=D.table := north_line_zero _ _
  have S:=((actual_exterior_area_smooth 2 D.table (.new e) (DL (.new e)).1).fderiv_right (m:=1) (by norm_num)).clm_apply (contDiffAt_const (c:=p))
  have wl:=S.differentiableAt (by norm_num)
  rw [←F] at wl
  have wc : DifferentiableAt ℝ w 0 := wl.comp 0 ((north_line_smooth 1 D.table D.variation).differentiable (by norm_num) 0)
  obtain ⟨j,d,h,k⟩:=(D.boundary_jet DL α (.new e)).add (E.boundary_jet ER β (.old e))
  have Z : d=0 := h.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq A)
  have T₀ : θ 0=0 := j.symm.trans A.self_of_nhds
  have T : HasDerivAt θ 0 0 := Z ▸ k
  have U:=wc.hasDerivAt.mul T
  have U' : HasDerivAt (fun t=>w t*θ t) 0 0 := by
    change HasDerivAt (w*θ) 0 0
    simpa only [T₀,mul_zero,add_zero] using U
  apply U'.congr_of_eventuallyEq
  filter_upwards [matching_cap_weight M DL ER p q P e] with t K
  dsimp only [w,θ];rw [←K,mul_add]

#print axioms matching_frozen_legs
#print axioms matching_cap_weight
#print axioms matching_cap_area_force
end
end SAQG.Causal.FacetTransport
