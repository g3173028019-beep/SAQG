import Gravity.Section09HamiltonSameTiltReference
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

theorem affine_actual_axial_covectors_on_physical_pullback
    (p : ChartParameters) (X : E→MovingInput) (L : G→L[ℝ]E) (φ : G→E) (hφ : ∀ a, HasFDerivAt φ L a) (z y : G)
    (A : AnalyticAt ℝ X (φ z))
    (M : AnalyticAt ℝ (movingActualMark p) (actualMovingMarkJet X (L y) (φ z))) :
    actualMovingMarkP p (X ∘ φ) y z=actualMovingMarkP p X (L y) (φ z) ∧
    actualMovingMarkQ p (X ∘ φ) y z=actualMovingMarkQ p X (L y) (φ z) := by
  let Z:=actualMovingMarkJet X (L y)
  let Z' := actualMovingMarkJet (X ∘ φ) y
  have A' : ∀ᶠ a in 𝓝 z,AnalyticAt ℝ X (φ a) :=
    (hφ z).continuousAt.tendsto.eventually A.eventually_analyticAt
  have J : Z'=ᶠ[𝓝 z] Z ∘ φ := A'.mono (fun a ha=>by
    have D:= (ha.differentiableAt.hasFDerivAt.comp a (hφ a)).fderiv
    exact Prod.ext rfl (congrArg (fun B : G→L[ℝ]MovingInput=>B y) D))
  have P : actualMovingMarkP p (X ∘ φ) y =ᶠ[𝓝 z] actualMovingMarkP p X (L y) ∘ φ :=
    J.mono (fun a ha=>congrArg (covectorP (movingActualMark p)) ha)
  have Zs : AnalyticAt ℝ Z (φ z) := A.prod
    (((ContinuousLinearMap.apply ℝ MovingInput (L y)).analyticAt _).comp A.fderiv)
  let R : ((MovingInput×MovingInput)→L[ℝ]ℝ)→L[ℝ](MovingInput→L[ℝ]ℝ) :=
    (ContinuousLinearMap.compL ℝ MovingInput (MovingInput×MovingInput) ℝ).flip
      (ContinuousLinearMap.inr ℝ MovingInput MovingInput)
  have PP : AnalyticAt ℝ (actualMovingMarkP p X (L y)) (φ z) :=
    ((R.analyticAt _).comp M.fderiv).comp Zs
  have dP := P.fderiv_eq.trans (PP.differentiableAt.hasFDerivAt.comp z (hφ z)).fderiv
  refine ⟨P.eq_of_nhds,?_⟩
  unfold actualMovingMarkQ actualMovingMarkS
  rw [dP,ContinuousLinearMap.comp_apply]
  change covectorS (movingActualMark p) (Z' z)-
    fderiv ℝ (actualMovingMarkP p X (L y)) (φ z) (L y) =
    covectorS (movingActualMark p) (Z (φ z))-
    fderiv ℝ (actualMovingMarkP p X (L y)) (φ z) (L y)
  rw [J.eq_of_nhds]
  rfl

theorem affine_actual_axial_det_on_physical_pullback
    (p : ChartParameters) (X : E→MovingInput) (L : G→L[ℝ]E) (φ : G→E) (hφ : ∀ a, HasFDerivAt φ L a)
    (d : Fin 4→G) (z : G) (A : AnalyticAt ℝ X (φ z))
    (M : AnalyticAt ℝ (movingActualMark p) (actualMovingMarkJet X (L (d 3)) (φ z))) :
    actualMovingMarkAxialDet p (X ∘ φ) d z=
      actualMovingMarkAxialDet p X (fun i=>L (d i)) (φ z) := by
  obtain ⟨P,Q⟩:=affine_actual_axial_covectors_on_physical_pullback p X L φ hφ z (d 3) A M
  have D:= (A.differentiableAt.hasFDerivAt.comp z (hφ z)).fderiv
  unfold actualMovingMarkAxialDet
  simp only [P,Q,D,ContinuousLinearMap.comp_apply]


open scoped ContDiff
theorem sliceJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : E→V) (L : G→L[ℝ]E) (φ : G→E) (hφ : ∀ a, HasFDerivAt φ L a)
    (d : Fin 4→G) (r : ℕ) {U : Set E} (o : IsOpen U) (s : ContDiffOn ℝ ∞ X U)
    (z : G) (hz : φ z∈U) :
    actualCorrectionDirectionalJet d r (X ∘ φ) z =
      actualCorrectionDirectionalJet (fun i=>L (d i)) r X (φ z) := by
  induction r generalizing z with
  | zero => rfl
  | succ r ih =>
    funext j
    let A := actualCorrectionDirectionalJet d r (X ∘ φ)
    let B := actualCorrectionDirectionalJet (fun i=>L (d i)) r X
    have eq : A =ᶠ[𝓝 z] B ∘ φ :=
      ((hφ z).continuousAt.eventually (o.mem_nhds hz)).mono fun y h=>ih y h
    have sc := original_actual_directional_jet_smooth (fun i=>L (d i)) X r o s
    have sj := ((contDiffOn_pi.mp sc (Fin.tail j)) _ hz).contDiffAt (o.mem_nhds hz)
    have ap : (fun w=>A w (Fin.tail j)) =ᶠ[𝓝 z] ((fun w=>B w (Fin.tail j)) ∘ φ) :=
      eq.mono (fun w h=>congrFun h _)
    have de := ap.fderiv_eq.trans (((sj.differentiableAt (by simp)).hasFDerivAt.comp z (hφ z)).fderiv)
    simp only [actualCorrectionDirectionalJet,ih z hz]
    have d' : (fun i=>fderiv ℝ (fun w=>A w (Fin.tail j)) z (d i)) =
        (fun i=>fderiv ℝ (fun w=>B w (Fin.tail j)) (φ z) (L (d i))) := by
      rw [de]
      rfl
    exact congrArg (fun f : Fin 4→V=>Fin.cases (motive:=fun _=>V) (B (φ z) (Fin.tail j)) f (j 0)) d'
#print axioms sliceJet
end SAQG.Sections.Gravity.MaterialGramConnection

