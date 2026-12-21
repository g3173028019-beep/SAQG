import Gravity.Section09MovingInducedGramTransport

/-! Literal equivalence of the donor's compensated metric/mark line
and the manuscript's moving-coordinate Hamilton filled output. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Matrix Filter Set
open scoped Topology BigOperators ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Hamilton09
attribute [local irreducible] targetPair movingLaboratory movingU movingInv movingActualMark

namespace Moving9.Site
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual

/-- The actual scalar field at each t is the same metric pullback the
donor differentiates. No equality between nonlinear chart-coordinate
straight lines and physical lines is asserted by this lemma. -/
theorem original_moving_donor_curve_is_full_Hamilton_filled
    (L : Site MovingInput) (coord : L.d=d) (ψ Ψ : MovingInput→MovingInput)
    (χ : MovingInput→ℝ) (B h : MovingInput→MaterialSmallMatrix) (c m : MovingInput→ℝ)
    (q : MovingInput) (t : ℝ)
    (hψ : DifferentiableAt ℝ ψ q) (ψPlane : RespectsMaterialCoordinatePlane ψ d e q) :
    let u := actualMaterialTensorPullback Ψ d e h
    let W := L.correction u m
    let ξ := L.shift u m
    let α := materialAxialRetreat d ξ t
    let Xₜ := fun x=>L.X x+t • W x
    DifferentiableAt ℝ α (ψ q) →
    RespectsMaterialCoordinatePlane α d e (ψ q) →
    (∀ k,DifferentiableAt ℝ (fun y=>movingLaboratory L.p (Xₜ y) k) (α (ψ q))) →
    DifferentiableAt ℝ (movingU L.p∘Xₜ) (α (ψ q)) →
    MaterialSmoothFieldAt (movingLaboratory L.p ∘ L.path u m)
      (movingU L.p ∘ L.path u m) (movingInv L.p ∘ L.path u m) (t,ψ q) →
    filledMovingResponse L ψ Ψ e χ B h c m t q =
      fullHamiltonFilledLine L.p L.X ψ W ξ χ B h c m t q := by
  intro u W ξ α Xₜ hα αPlane hF hU hP
  have siteEq : (fun x=>L.path u m (t,x))=Xₜ∘α := by
    funext x
    simp only [path,move,coord,Function.comp_apply,α,Xₜ,W,ξ]
  have Hp : ∀ a b,L.pathMetric u m (t,ψ q) a b =
      actualMaterialTensorPullback α d e (actualHamiltonMetric L.p Xₜ) (ψ q) a b := by
    intro i j
    have C := original_actual_joint_material_metric_value L.p.κ
      (movingLaboratory L.p ∘ L.path u m) (movingU L.p ∘ L.path u m)
      (movingInv L.p ∘ L.path u m) L.d t (ψ q) hP i j
    have E := original_moving_induced_gram_transport L.p.κ (movingLaboratory L.p∘Xₜ)
      (movingU L.p∘Xₜ) (movingInv L.p∘Xₜ) α d e (ψ q) i j hα αPlane hF hU
    dsimp only [pathMetric]
    refine C.trans ?_
    have F0 : (fun x=>movingLaboratory L.p (L.path u m (t,x))) =
        (movingLaboratory L.p ∘ Xₜ)∘α := congrArg (fun f=>movingLaboratory L.p ∘ f) siteEq
    have U0 : (fun x=>movingU L.p (L.path u m (t,x))) =
        (movingU L.p ∘ Xₜ)∘α := congrArg (fun f=>movingU L.p ∘ f) siteEq
    have I0 : (fun x=>movingInv L.p (L.path u m (t,x))) =
        (movingInv L.p ∘ Xₜ)∘α := congrArg (fun f=>movingInv L.p ∘ f) siteEq
    change inducedGram L.p.κ (fun x=>movingLaboratory L.p (L.path u m (t,x)))
        (fun x=>movingU L.p (L.path u m (t,x))) (fun x=>movingInv L.p (L.path u m (t,x)))
        (L.d i) (L.d j) (ψ q) = _
    rw [F0,U0,I0,coord]
    exact E
  let g := actualHamiltonMetric L.p Xₜ
  have P : actualMaterialTensorPullback ψ d e (fun x=>L.pathMetric u m (t,x)) q =
      actualMaterialTensorPullback (α∘ψ) d e g q := by
    have C := original_actual_material_pullback_comp α ψ d e g q hα hψ ψPlane
    refine Eq.trans ?_ C.symm
    ext i j
    simp only [actualMaterialTensorPullback,Matrix.of_apply,Hp,g]
  have E : actualMaterialTensorPullback ψ L.d e
      (fun x=>L.pathMetric (actualMaterialTensorPullback Ψ L.d e h) m (t,x)) q =
      actualMaterialTensorPullback (α∘ψ) d e g q := by
    simpa only [coord,u] using P
  let b := fun x => (B x+t • h x,c x+t*m x)
  have M : movingActualMark L.p
      (actualMovingMarkJet (fun x=>L.X x+t •
        L.correction (actualMaterialTensorPullback Ψ L.d e h) m x) (L.d 3) q) =
      actualHamiltonMark L.p Xₜ q := by
    simp only [coord,u,W,Xₜ,actualHamiltonMark,actualMovingMarkJet]
  change χ q •
      (actualMaterialTensorPullback ψ L.d e
        (fun x=>L.pathMetric (actualMaterialTensorPullback Ψ L.d e h) m (t,x)) q,
       movingActualMark L.p (actualMovingMarkJet (fun x=>L.X x+t •
         L.correction (actualMaterialTensorPullback Ψ L.d e h) m x) (L.d 3) q))+
       (1-χ q) • b q =
    χ q • (actualMaterialTensorPullback (α∘ψ) d e g q,actualHamiltonMark L.p Xₜ q)+
       (1-χ q) • b q
  rw [E,M]

#print axioms original_moving_donor_curve_is_full_Hamilton_filled
end Moving9.Site
end SAQG.Sections.Gravity.MaterialGramConnection
