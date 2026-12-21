import Gravity.MaterialCKMarkCovectorDeck
import Gravity.MaterialCKConnectionDeck
import Gravity.MaterialAnalyticConnectionDecode

/-! Covariance of the actual scalar L_s in §9, not an input asserting
a coordinate forcing equality. It uses the true mark Hessian and the
actual decoded connection, and differentiates their deck transports. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark decodedConnectionCorrection

private theorem source_path_at_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a b : Y) : HasDerivAt (straight a b) b 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const b).const_add a
  change HasDerivAt (straight a b) (1 • b) 0 at h
  simpa only [one_smul] using h

private theorem mark_deck_commutes_straight (z d : MovingInput×MovingInput) (s : ℝ) :
    markDeckPoint (straight z d s)=straight (markDeckPoint z) (markDeckRate d) s := by
  apply Prod.ext
  · exact registered_deck_on_line z.1 d.1 s
  · change literalDeckRateCLM (z.2+s • d.2)=
      literalDeckRateCLM z.2+s • literalDeckRateCLM d.2
    rw [map_add,map_smul]

private theorem eventual_on_straight {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b : Y} {P : Y→Prop} (h : ∀ᶠ x in 𝓝 a, P x) :
    ∀ᶠ s in 𝓝 (0:ℝ), P (straight a b s) := by
  have hc := (source_path_at_zero a b).continuousAt
  have ha : straight a b 0=a := by simp [straight]
  rw [ContinuousAt,ha] at hc
  exact hc.eventually h

def ActualMarkSmoothAroundDeck (p : ChartParameters) (z : MovingInput×MovingInput) : Prop :=
  ∀ᶠ w in 𝓝 z,
    AnalyticAt ℝ (movingActualMark p) w ∧ AnalyticAt ℝ (movingActualMark p) (markDeckPoint w) ∧
    (∀ᶠ q in 𝓝 w, DifferentiableAt ℝ (movingU p) q.1 ∧
      DifferentiableAt ℝ (movingU p) (registeredDeck q.1))

theorem original_actual_mark_Hessian_deck (p : ChartParameters) (z d e : MovingInput×MovingInput)
    (h : ActualMarkSmoothAroundDeck p z) :
    fderiv ℝ (fderiv ℝ (movingActualMark p)) (markDeckPoint z) (markDeckRate d) (markDeckRate e)=
      fderiv ℝ (fderiv ℝ (movingActualMark p)) z d e := by
  let F := fderiv ℝ (movingActualMark p)
  let L (w : MovingInput×MovingInput) : ((MovingInput×MovingInput)→L[ℝ]ℝ)→L[ℝ]ℝ :=
    ContinuousLinearMap.apply ℝ ℝ w
  have ha : AnalyticAt ℝ F z := h.self_of_nhds.1.fderiv
  have hb : AnalyticAt ℝ F (markDeckPoint z) := h.self_of_nhds.2.1.fderiv
  have h₁ := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (source_path_at_zero z d)
    (by simp [straight])
  have h₂ := hb.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (source_path_at_zero (markDeckPoint z) (markDeckRate d)) (by simp [straight])
  have H₁ := (L e).hasFDerivAt.comp_hasDerivAt 0 h₁
  have H₂ := (L (markDeckRate e)).hasFDerivAt.comp_hasDerivAt 0 h₂
  have hep : (fun s=>F (straight (markDeckPoint z) (markDeckRate d) s) (markDeckRate e)) =ᶠ[𝓝 (0:ℝ)]
      fun s=>F (straight z d s) e := by
    filter_upwards [eventual_on_straight (a:=z) (b:=d) h] with s hs
    rw [←mark_deck_commutes_straight]
    exact original_material_mark_differential_deck p (straight z d s) e
      hs.1.differentiableAt hs.2.1.differentiableAt hs.2.2
  exact H₂.unique (H₁.congr_of_eventuallyEq hep)

structure ActualConnectionDeckNeighborhood (p : ChartParameters) (z : MovingInput×MovingInput) : Prop where
  around : ∀ᶠ w in 𝓝 z,
    AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) w.1 ∧
    AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (registeredDeck w.1) ∧
    (offsetDecodedMatrix p w.1).det≠0 ∧ (offsetDecodedMatrix p (registeredDeck w.1)).det≠0 ∧
    (∀ᶠ s in 𝓝 (0:ℝ),
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (straight w.1 w.2 s) ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p)
        (straight (registeredDeck w.1) (registeredDeckRate w.2) s))

def actualPairConnection (p : ChartParameters) (w : MovingInput×MovingInput) : MovingInput :=
  decodedConnectionCorrection p w.1 w.2

/-- Both the correction and its angular differentiation obey the same
registered linear action. The lower angular derivative of the
decoder is thereby constrained by the actual source geometry. -/
theorem original_actual_CK_connection_and_derivative_deck
    (p : ChartParameters) (z d : MovingInput×MovingInput)
    (h : ActualConnectionDeckNeighborhood p z) :
    actualPairConnection p (markDeckPoint z)=registeredDeckRate (actualPairConnection p z) ∧
    fderiv ℝ (actualPairConnection p) (markDeckPoint z) (markDeckRate d)=
      registeredDeckRate (fderiv ℝ (actualPairConnection p) z d) := by
  have ⟨ha,hb,hD,hD',hline⟩ := h.around.self_of_nhds
  have hab : actualPairConnection p (markDeckPoint z)=registeredDeckRate (actualPairConnection p z) :=
    original_actual_decoded_connection_deck p z.1 z.2 ha hb hD hD' hline
  refine ⟨hab,?_⟩
  have hA : AnalyticAt ℝ (actualPairConnection p) z := analytic_decodedConnectionCorrection p _ _ ha hD
  have hB : AnalyticAt ℝ (actualPairConnection p) (markDeckPoint z) :=
    analytic_decodedConnectionCorrection p _ _ hb hD'
  have h₁ := hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (source_path_at_zero z d)
    (by simp [straight])
  have h₂ := hB.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (source_path_at_zero (markDeckPoint z) (markDeckRate d)) (by simp [straight])
  have H₁ := literalDeckRateCLM.hasFDerivAt.comp_hasDerivAt 0 h₁
  have hE : (fun s=>actualPairConnection p (straight (markDeckPoint z) (markDeckRate d) s)) =ᶠ[𝓝 (0:ℝ)]
      fun s=>literalDeckRateCLM (actualPairConnection p (straight z d s)) := by
    filter_upwards [eventual_on_straight (a:=z) (b:=d) h.around] with s hs
    rw [←mark_deck_commutes_straight]
    exact original_actual_decoded_connection_deck p (straight z d s).1 (straight z d s).2
      hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  exact h₂.unique (H₁.congr_of_eventuallyEq hE)

theorem original_actual_lower_mark_remainder_deck
    (p : ChartParameters) (j : LowerAngularJet MovingInput)
    (hM : ActualMarkSmoothAroundDeck p (j.q,j.qy))
    (hΓ : ActualConnectionDeckNeighborhood p (j.q,j.qs)) :
    localJetRemainder (movingActualMark p) (actualPairConnection p) (registeredAngularJet j)=
      localJetRemainder (movingActualMark p) (actualPairConnection p) j := by
  let z := (j.q,j.qy)
  let v := (j.qs,j.qsy)
  let k := (j.q,j.qs)
  let d := (j.qy,j.qsy)
  let Γ := actualPairConnection p
  have hH := original_actual_mark_Hessian_deck p z v v hM
  have hΓ0 := original_actual_CK_connection_and_derivative_deck p k d hΓ
  have ⟨ha,hb,hc⟩ := hM.self_of_nhds
  have hS := (original_material_mark_P_S_covectors_deck p z (Γ k)
    ha.differentiableAt hb.differentiableAt hc).2
  have hP := (original_material_mark_P_S_covectors_deck p z (fderiv ℝ Γ k d)
    ha.differentiableAt hb.differentiableAt hc).1
  change fderiv ℝ (fderiv ℝ (movingActualMark p)) (markDeckPoint z) (markDeckRate v) (markDeckRate v) -
      covectorS (movingActualMark p) (markDeckPoint z) (Γ (markDeckPoint k)) -
      covectorP (movingActualMark p) (markDeckPoint z) (fderiv ℝ Γ (markDeckPoint k) (markDeckRate d))=
    fderiv ℝ (fderiv ℝ (movingActualMark p)) z v v -
      covectorS (movingActualMark p) z (Γ k) - covectorP (movingActualMark p) z (fderiv ℝ Γ k d)
  have hΓval : Γ (markDeckPoint k)=registeredDeckRate (Γ k) := hΓ0.1
  have hΓder : fderiv ℝ Γ (markDeckPoint k) (markDeckRate d)=
      registeredDeckRate (fderiv ℝ Γ k d) := hΓ0.2
  rw [hΓval,hΓder,hS,hP,hH]

#print axioms original_actual_mark_Hessian_deck
#print axioms original_actual_CK_connection_and_derivative_deck
#print axioms original_actual_lower_mark_remainder_deck
end SAQG.Sections.Gravity.MaterialGramConnection
