import Gravity.MaterialMarkSeam
import Gravity.MaterialCKRegisteredCircle
import Gravity.MaterialCKJetOrder

/-! The seam's first and angularly corrected second physical registration
covectors use the actual signed offset map, not a conjectured invariant
number. Prove transport by differentiating the known invariant mark. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.MaterialExterior (originalRegisteredOffsetTwist)

def literalDeckRateCLM : MovingInput→L[ℝ]MovingInput :=
  (ContinuousLinearMap.id ℝ Spacetime).prodMap originalRegisteredOffsetTwist

private theorem deck_rate_eq (u : MovingInput) : literalDeckRateCLM u=registeredDeckRate u := rfl

private theorem deck_line_rate (u w : MovingInput) (s : ℝ) :
    registeredDeckRate (straight u w s)=straight (registeredDeckRate u) (registeredDeckRate w) s := by
  simp only [straight,←deck_rate_eq,map_add,map_smul]

private theorem has_straight_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a b : X) : HasDerivAt (straight a b) b 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const b).const_add a
  change HasDerivAt (straight a b) (1 • b) 0 at h
  simpa only [one_smul] using h

def markDeckPoint (z : MovingInput×MovingInput) : MovingInput×MovingInput :=
  (registeredDeck z.1,registeredDeckRate z.2)
def markDeckRate (d : MovingInput×MovingInput) : MovingInput×MovingInput :=
  (registeredDeckRate d.1,registeredDeckRate d.2)

private theorem mark_deck_on_line (z d : MovingInput×MovingInput) (s : ℝ) :
    markDeckPoint (straight z d s)=straight (markDeckPoint z) (markDeckRate d) s := by
  apply Prod.ext
  · exact registered_deck_on_line z.1 d.1 s
  · exact deck_line_rate z.2 d.2 s

theorem original_material_mark_differential_deck
    (p : ChartParameters) (z d : MovingInput×MovingInput)
    (h : DifferentiableAt ℝ (movingActualMark p) z)
    (h' : DifferentiableAt ℝ (movingActualMark p) (markDeckPoint z))
    (hU : ∀ᶠ q in 𝓝 z,
      DifferentiableAt ℝ (movingU p) q.1 ∧ DifferentiableAt ℝ (movingU p) (registeredDeck q.1)) :
    fderiv ℝ (movingActualMark p) (markDeckPoint z) (markDeckRate d)=
      fderiv ℝ (movingActualMark p) z d := by
  have h₁ := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (has_straight_derivative z d) (by simp [straight])
  have h₂ := h'.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (has_straight_derivative (markDeckPoint z) (markDeckRate d)) (by simp [straight])
  have hnear : ∀ᶠ s in 𝓝 (0:ℝ),
      DifferentiableAt ℝ (movingU p) (straight z d s).1 ∧
      DifferentiableAt ℝ (movingU p) (registeredDeck (straight z d s).1) := by
    have hh := (has_straight_derivative z d).continuousAt
    have hp : straight z d 0=z := by simp [straight]
    rw [ContinuousAt,hp] at hh
    exact hh.eventually hU
  have he : (fun s=>movingActualMark p (straight (markDeckPoint z) (markDeckRate d) s)) =ᶠ[𝓝 (0:ℝ)]
      fun s=>movingActualMark p (straight z d s) := by
    filter_upwards [hnear] with s hs
    rw [←mark_deck_on_line]
    exact literal_mark_deck_invariant p (straight z d s).1 (straight z d s).2 hs.1 hs.2
  exact h₂.unique (h₁.congr_of_eventuallyEq he)

theorem original_material_mark_P_S_covectors_deck
    (p : ChartParameters) (z : MovingInput×MovingInput) (w : MovingInput)
    (h : DifferentiableAt ℝ (movingActualMark p) z)
    (h' : DifferentiableAt ℝ (movingActualMark p) (markDeckPoint z))
    (hU : ∀ᶠ q in 𝓝 z,
      DifferentiableAt ℝ (movingU p) q.1 ∧ DifferentiableAt ℝ (movingU p) (registeredDeck q.1)) :
    covectorP (movingActualMark p) (markDeckPoint z) (registeredDeckRate w)=
      covectorP (movingActualMark p) z w ∧
    covectorS (movingActualMark p) (markDeckPoint z) (registeredDeckRate w)=
      covectorS (movingActualMark p) z w := by
  have hzero : registeredDeckRate (0:MovingInput)=0 := by rw [←deck_rate_eq,map_zero]
  constructor
  · have H := original_material_mark_differential_deck p z (0,w) h h' hU
    simpa only [covectorP,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,markDeckRate,hzero] using H
  · have H := original_material_mark_differential_deck p z (w,0) h h' hU
    simpa only [covectorS,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,markDeckRate,hzero] using H

def registeredAngularJet (j : LowerAngularJet MovingInput) : LowerAngularJet MovingInput :=
  ⟨registeredDeck j.q,registeredDeckRate j.qy,registeredDeckRate j.qyy,
    registeredDeckRate j.qs,registeredDeckRate j.qsy⟩

private theorem covectorP_analytic_at {M : MovingInput×MovingInput→ℝ}
    {z : MovingInput×MovingInput} (h : AnalyticAt ℝ M z) :
    AnalyticAt ℝ (covectorP M) z := by
  let pre (v : MovingInput→L[ℝ](MovingInput×MovingInput)) :
      ((MovingInput×MovingInput)→L[ℝ]ℝ)→L[ℝ](MovingInput→L[ℝ]ℝ) :=
    (ContinuousLinearMap.compL ℝ MovingInput (MovingInput×MovingInput) ℝ).flip v
  exact ((pre (ContinuousLinearMap.inr ℝ MovingInput MovingInput)).analyticAt _).comp h.fderiv

theorem original_material_angular_corrected_Q_deck
    (p : ChartParameters) (j : LowerAngularJet MovingInput) (w : MovingInput)
    (hO : ∀ᶠ z in 𝓝 (j.q,j.qy),
      AnalyticAt ℝ (movingActualMark p) z ∧ AnalyticAt ℝ (movingActualMark p) (markDeckPoint z) ∧
      (∀ᶠ q in 𝓝 z,
        DifferentiableAt ℝ (movingU p) q.1 ∧ DifferentiableAt ℝ (movingU p) (registeredDeck q.1))) :
    localJetQ (movingActualMark p) (registeredAngularJet j) (registeredDeckRate w)=
      localJetQ (movingActualMark p) j w := by
  let M := movingActualMark p
  let z := (j.q,j.qy)
  let d := (j.qy,j.qyy)
  have ⟨h,h',hU⟩ := hO.self_of_nhds
  have hv := original_material_mark_P_S_covectors_deck p z w h.differentiableAt h'.differentiableAt hU
  have hP : AnalyticAt ℝ (covectorP M) z := covectorP_analytic_at h
  have hP' : AnalyticAt ℝ (covectorP M) (markDeckPoint z) := covectorP_analytic_at h'
  have h₁ := hP.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (has_straight_derivative z d)
    (by simp [straight])
  have h₂ := hP'.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (has_straight_derivative (markDeckPoint z) (markDeckRate d)) (by simp [straight])
  let eval (u : MovingInput) : (MovingInput→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ u
  have he₁ := (eval w).hasFDerivAt.comp_hasDerivAt 0 h₁
  have he₂ := (eval (registeredDeckRate w)).hasFDerivAt.comp_hasDerivAt 0 h₂
  have hnear : ∀ᶠ s in 𝓝 (0:ℝ),
      AnalyticAt ℝ (movingActualMark p) (straight z d s) ∧
      AnalyticAt ℝ (movingActualMark p) (markDeckPoint (straight z d s)) ∧
      (∀ᶠ q in 𝓝 (straight z d s),
        DifferentiableAt ℝ (movingU p) q.1 ∧ DifferentiableAt ℝ (movingU p) (registeredDeck q.1)) := by
    have hh := (has_straight_derivative z d).continuousAt
    have hp : straight z d 0=z := by simp [straight]
    rw [ContinuousAt,hp] at hh
    exact hh.eventually hO
  have he :
      (fun s=>covectorP M (straight (markDeckPoint z) (markDeckRate d) s) (registeredDeckRate w)) =ᶠ[𝓝 (0:ℝ)]
        fun s=>covectorP M (straight z d s) w := by
    filter_upwards [hnear] with s hs
    rw [←mark_deck_on_line]
    exact (original_material_mark_P_S_covectors_deck p (straight z d s) w
      hs.1.differentiableAt hs.2.1.differentiableAt hs.2.2).1
  have hder : fderiv ℝ (covectorP M) (markDeckPoint z) (markDeckRate d) (registeredDeckRate w)=
      fderiv ℝ (covectorP M) z d w := he₂.unique (he₁.congr_of_eventuallyEq he)
  change covectorS M (markDeckPoint z) (registeredDeckRate w) -
      fderiv ℝ (covectorP M) (markDeckPoint z) (markDeckRate d) (registeredDeckRate w)=
      covectorS M z w - fderiv ℝ (covectorP M) z d w
  rw [hv.2,hder]

#print axioms original_material_mark_differential_deck
#print axioms original_material_mark_P_S_covectors_deck
#print axioms original_material_angular_corrected_Q_deck
end SAQG.Sections.Gravity.MaterialGramConnection
