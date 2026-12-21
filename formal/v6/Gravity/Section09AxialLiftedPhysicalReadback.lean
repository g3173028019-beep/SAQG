import Gravity.Section09ActualCorrectionMovingMark
import Gravity.MaterialActualAxialPhysicalChart

/-! Adding the passive target-offset coordinates to the same physical
history leaves the two actual P/Q columns unchanged. In particular
the angular derivative in Q is transported, not assumed invariant. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
open Filter Set ContinuousLinearMap
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem original_actual_axial_covectors_on_linear_physical_pullback
    (p : ChartParameters) (X : E→MovingInput) (L : G→L[ℝ]E) (z y : G)
    (A : AnalyticAt ℝ X (L z))
    (M : AnalyticAt ℝ (movingActualMark p) (actualMovingMarkJet X (L y) (L z))) :
    actualMovingMarkP p (X ∘ L) y z=actualMovingMarkP p X (L y) (L z) ∧
    actualMovingMarkQ p (X ∘ L) y z=actualMovingMarkQ p X (L y) (L z) := by
  let Z:=actualMovingMarkJet X (L y)
  let Z' := actualMovingMarkJet (X ∘ L) y
  have A' : ∀ᶠ a in 𝓝 z,AnalyticAt ℝ X (L a) :=
    L.continuous.continuousAt.tendsto.eventually A.eventually_analyticAt
  have J : Z'=ᶠ[𝓝 z] Z ∘ L := A'.mono (fun a ha=>by
    have D:= (ha.differentiableAt.hasFDerivAt.comp a L.hasFDerivAt).fderiv
    exact Prod.ext rfl (congrArg (fun B : G→L[ℝ]MovingInput=>B y) D))
  have P : actualMovingMarkP p (X ∘ L) y =ᶠ[𝓝 z] actualMovingMarkP p X (L y) ∘ L :=
    J.mono (fun a ha=>congrArg (covectorP (movingActualMark p)) ha)
  have Zs : AnalyticAt ℝ Z (L z) := A.prod
    (((ContinuousLinearMap.apply ℝ MovingInput (L y)).analyticAt _).comp A.fderiv)
  let R : ((MovingInput×MovingInput)→L[ℝ]ℝ)→L[ℝ](MovingInput→L[ℝ]ℝ) :=
    (ContinuousLinearMap.compL ℝ MovingInput (MovingInput×MovingInput) ℝ).flip
      (ContinuousLinearMap.inr ℝ MovingInput MovingInput)
  have PP : AnalyticAt ℝ (actualMovingMarkP p X (L y)) (L z) :=
    ((R.analyticAt _).comp M.fderiv).comp Zs
  have dP := P.fderiv_eq.trans (PP.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  refine ⟨P.eq_of_nhds,?_⟩
  unfold actualMovingMarkQ actualMovingMarkS
  rw [dP,ContinuousLinearMap.comp_apply]
  change covectorS (movingActualMark p) (Z' z)-
    fderiv ℝ (actualMovingMarkP p X (L y)) (L z) (L y) =
    covectorS (movingActualMark p) (Z (L z))-
    fderiv ℝ (actualMovingMarkP p X (L y)) (L z) (L y)
  rw [J.eq_of_nhds]
  rfl

theorem original_actual_axial_det_on_linear_physical_pullback
    (p : ChartParameters) (X : E→MovingInput) (L : G→L[ℝ]E)
    (d : Fin 4→G) (z : G) (A : AnalyticAt ℝ X (L z))
    (M : AnalyticAt ℝ (movingActualMark p) (actualMovingMarkJet X (L (d 3)) (L z))) :
    actualMovingMarkAxialDet p (X ∘ L) d z=
      actualMovingMarkAxialDet p X (fun i=>L (d i)) (L z) := by
  obtain ⟨P,Q⟩:=original_actual_axial_covectors_on_linear_physical_pullback p X L z (d 3) A M
  have D:= (A.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  unfold actualMovingMarkAxialDet
  simp only [P,Q,D,ContinuousLinearMap.comp_apply]

theorem original_actual_offset_free_axial_det
    (p : ChartParameters) (X : Spacetime→MovingInput) (z : MovingInput)
    (A : AnalyticAt ℝ X z.1)
    (M : AnalyticAt ℝ (movingActualMark p)
      (actualMovingMarkJet X (originalMaterialSpacetimeDirections 3).1 z.1)) :
    actualMovingMarkAxialDet p (fun q : MovingInput=>X q.1) originalMaterialSpacetimeDirections z=
      actualMovingMarkAxialDet p X (fun i=>(originalMaterialSpacetimeDirections i).1) z.1 :=
  original_actual_axial_det_on_linear_physical_pullback p X (ContinuousLinearMap.fst ℝ Spacetime FieldOffsets)
    originalMaterialSpacetimeDirections z A M

#print axioms original_actual_axial_covectors_on_linear_physical_pullback
#print axioms original_actual_axial_det_on_linear_physical_pullback
#print axioms original_actual_offset_free_axial_det
end SAQG.Sections.Gravity.MaterialGramConnection
