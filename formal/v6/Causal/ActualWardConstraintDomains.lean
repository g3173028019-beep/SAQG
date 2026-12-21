import Causal.ActualWardInheritedCutPhase
import Causal.ActualAllHeightRefinement
import Causal.CutConstraintQuotient
import Causal.CutConstraintIntertwining

/-! Apply the actual cut-only anchored endpoint phase to the four
fiberwise differential constraints and to the source's reduced unitary.
The ζ-fibers are not mistaken for flat-volume L² states. -/
namespace SAQG.Causal.FacetTransport
open scoped BigOperators Interval
noncomputable section
set_option maxHeartbeats 400000

def wardCoordinates (z : TipDirections) (q : ℝ) : CutCoordinates := Fin.lastCases q z

private theorem ward_coordinate_component_smooth (q : ℝ) (i : Fin 5) :
    ContDiff ℝ 2 (fun z : TipDirections => wardCoordinates z q i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [wardCoordinates,Fin.lastCases_last] using (contDiff_const (c:=q))
  · have F : ContDiff ℝ 2 (fun z : TipDirections => z j) := by fun_prop
    simpa only [wardCoordinates,Fin.lastCases_castSucc] using F

private theorem ward_outgoing_phase_fiber_smooth (M : EndpointQuadratic) (q : ℝ) :
    ContDiff ℝ 2 (fun z : TipDirections => outgoingPhase M (wardCoordinates z q)) := by
  unfold outgoingPhase bilinearCut
  apply ContDiff.div_const
  apply ContDiff.add
  · apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    exact ((ward_coordinate_component_smooth q i).mul contDiff_const).mul
      (ward_coordinate_component_smooth q j)
  · exact contDiff_const.mul ((ward_coordinate_component_smooth q 4).pow 2)

def ActualCutAnchorData.constraintPhase (A : ActualCutAnchorData) (p c : ℝ)
    (L : 1<p) (R : p<3) : ConstraintPhase :=
  fun z q => A.cutPhase p c L R (wardCoordinates z q)

theorem actual_inherited_phase_fiber_smooth (A : ActualCutAnchorData) {p c : ℝ}
    (L : 1<p) (R : p<3) (q : ℝ) :
    ContDiff ℝ 2 (fun z : TipDirections => A.constraintPhase p c L R z q) := by
  unfold ActualCutAnchorData.constraintPhase ActualCutAnchorData.cutPhase
  exact ward_outgoing_phase_fiber_smooth _ q

theorem actual_inherited_refined_cut_preserves_constraints_and_norm
    (A : ActualCutAnchorData) {x y c ħ : ℝ} (X : 1<x) (XY : x<y) (Y : y<3)
    (hc : 0<c) (hh : ħ≠0) (ψ : Wave) :
    let G := A.constraintPhase y c (X.trans XY) Y
    let C := actualRefinementClockCoeff c hc
    let E := (sourceReferenceEquatorRat:ℝ)
    let Z := (sourceReferencePolesRat:ℝ)
    let T := refinedInterval C heightMetricA E Z x y
    let φ := reducedUnitary ħ T ψ
    (∀ i z q, tipConstraint ħ G i (constraintDress ħ G (fun _ q => φ q)) z q=0) ∧
      ‖φ‖=‖ψ‖ := by
  exact cut_constraint_step_preserves_joint_kernel_and_norm hh
    (fun q => (actual_inherited_phase_fiber_smooth A (X.trans XY) Y q).of_le (by norm_num)) ψ

theorem actual_inherited_dressed_kernel_satisfies_outgoing_constraints
    (A : ActualCutAnchorData) {x y c ħ : ℝ} (X : 1<x) (XY : x<y) (Y : y<3)
    (hh : ħ≠0) (K : ℝ→ℝ→ℂ) (i : Fin 4) (u z : TipDirections) (q r : ℝ) :
    let Gx := A.constraintPhase x c X (XY.trans Y)
    let Gy := A.constraintPhase y c (X.trans XY) Y
    tipConstraint ħ Gy i (fun v s => dressedCutKernel ħ Gx Gy K v s z q) u r=0 := by
  exact dressed_cut_kernel_outgoing_constraint hh _ _
    (fun t => (actual_inherited_phase_fiber_smooth A (X.trans XY) Y t).differentiable (by norm_num))
    K i u z q r

theorem actual_inherited_dressed_kernel_intertwines_incoming_gauge_test
    (A : ActualCutAnchorData) {x y c ħ : ℝ} (X : 1<x) (XY : x<y) (Y : y<3)
    (hh : ħ≠0) (K : ℝ→ℝ→ℂ) (f : ConstraintWave)
    (F : ∀ q, ContDiff ℝ 1 (fun z => f z q))
    (i : Fin 4) (u z : TipDirections) (q r a b : ℝ)
    (A0 : f (z+a•constraintAxis i) q=0) (B0 : f (z+b•constraintAxis i) q=0) :
    let Gx := A.constraintPhase x c X (XY.trans Y)
    let Gy := A.constraintPhase y c (X.trans XY) Y
    (∫ t in a..b,dressedCutKernel ħ Gx Gy K u r (z+t•constraintAxis i) q*
      tipConstraint ħ Gx i (constraintDress ħ Gx f) (z+t•constraintAxis i) q)=0 := by
  exact dressed_cut_kernel_intertwines_compact_gauge_test hh _ _
    (fun t => (actual_inherited_phase_fiber_smooth A X (XY.trans Y) t).differentiable (by norm_num))
    K f F i u z q r a b A0 B0

#print axioms actual_inherited_phase_fiber_smooth
#print axioms actual_inherited_refined_cut_preserves_constraints_and_norm
#print axioms actual_inherited_dressed_kernel_satisfies_outgoing_constraints
#print axioms actual_inherited_dressed_kernel_intertwines_incoming_gauge_test
end
end SAQG.Causal.FacetTransport
