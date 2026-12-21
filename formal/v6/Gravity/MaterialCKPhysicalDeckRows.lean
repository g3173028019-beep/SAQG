import Gravity.MaterialMarkSeam
import Gravity.MaterialGramCurvature

/-! Native metric/curvature seam data for §9 Cauchy chart. The two
physical charts have the same laboratory current and compact current
conjugated by the literal registered right return. The Gram readout is
therefore genuinely invariant at arbitrary analytic chart points. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank (bracket)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets

def physicalDeckTangent (V : Tangent) : Tangent :=
  (V.1, Ws*V.2*Ws)

theorem original_material_deck_lab_tangent (p : ChartParameters) (q v : MovingInput) (i : Fin 5)
    (h : DifferentiableAt ℝ (fun a=>movingLaboratory p a i) q)
    (h' : DifferentiableAt ℝ (fun a=>movingLaboratory p a i) (registeredDeck q)) :
    fderiv ℝ (fun a=>movingLaboratory p a i) (registeredDeck q) (registeredDeckRate v)=
      fderiv ℝ (fun a=>movingLaboratory p a i) q v := by
  have h₁ := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (quiet_native_straight_deriv q v) (by simp [straight])
  have h₂ := h'.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv (registeredDeck q) (registeredDeckRate v)) (by simp [straight])
  have he : (fun s : ℝ=>movingLaboratory p (straight (registeredDeck q) (registeredDeckRate v) s) i)=
      fun s => movingLaboratory p (straight q v s) i := by
    funext s
    rw [←registered_deck_on_line,(literal_registered_field_right_return p (straight q v s)).1]
  change HasDerivAt (fun s : ℝ=>movingLaboratory p (straight (registeredDeck q) (registeredDeckRate v) s) i)
    (fderiv ℝ (fun a=>movingLaboratory p a i) (registeredDeck q) (registeredDeckRate v)) 0 at h₂
  rw [he] at h₂
  exact h₂.unique h₁

theorem original_material_deck_lie_tangent (p : ChartParameters) (q v : MovingInput)
    (h : DifferentiableAt ℝ (movingU p) q)
    (h' : DifferentiableAt ℝ (movingU p) (registeredDeck q)) :
    lieRate (movingU p) (movingInv p) (registeredDeckRate v) (registeredDeck q)=
      Ws*lieRate (movingU p) (movingInv p) v q*Ws := by
  unfold lieRate directionalRate
  rw [literal_deck_inverse,literal_deck_compact_velocity p q v h h']
  simp only [Matrix.mul_assoc]

theorem original_material_chart_velocity_deck
    (p : ChartParameters) (q v : MovingInput)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (h' : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (registeredDeck q)) :
    targetVelocity (movingLaboratory p) (movingU p) (movingInv p)
      (registeredDeckRate v) (registeredDeck q)=
      physicalDeckTangent (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) v q) := by
  apply Prod.ext
  · funext i
    exact original_material_deck_lab_tangent p q v i (h.lab i).differentiableAt
      (h'.lab i).differentiableAt
  · exact original_material_deck_lie_tangent p q v h.compact.differentiableAt h'.compact.differentiableAt

theorem original_material_deck_pair_invariant (κ : ℝ) (X Y : Tangent) :
    targetPair κ (physicalDeckTangent X) (physicalDeckTangent Y)=targetPair κ X Y := by
  unfold targetPair physicalDeckTangent
  dsimp only
  rw [pair_conjugation _ _ _ _ _ source_return_involutive]

theorem original_material_full_gram_deck
    (p : ChartParameters) (q u v : MovingInput)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (h' : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (registeredDeck q)) :
    targetPair p.κ
      (targetVelocity (movingLaboratory p) (movingU p) (movingInv p)
        (registeredDeckRate u) (registeredDeck q))
      (targetVelocity (movingLaboratory p) (movingU p) (movingInv p)
        (registeredDeckRate v) (registeredDeck q))=
      targetPair p.κ (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) u q)
        (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) v q) := by
  rw [original_material_chart_velocity_deck p q u h h',original_material_chart_velocity_deck p q v h h',
    original_material_deck_pair_invariant]

private theorem physical_deck_compact_mul (X Y : M3) :
    (Ws*X*Ws)*(Ws*Y*Ws)=Ws*(X*Y)*Ws := by
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc Ws Ws, source_return_involutive,Matrix.one_mul]

private theorem physical_deck_bracket (X Y : M3) :
    bracket (Ws*X*Ws) (Ws*Y*Ws)=Ws*(bracket X Y)*Ws := by
  unfold bracket
  rw [physical_deck_compact_mul,physical_deck_compact_mul,Matrix.mul_sub,Matrix.sub_mul]

theorem original_material_curvature_deck (X Y Z : Tangent) :
    targetCurvature (physicalDeckTangent X) (physicalDeckTangent Y) (physicalDeckTangent Z)=
      physicalDeckTangent (targetCurvature X Y Z) := by
  apply Prod.ext
  · rfl
  · change (-1/4:ℝ) • bracket (bracket (Ws*X.2*Ws) (Ws*Y.2*Ws)) (Ws*Z.2*Ws)=
      Ws*((-1/4:ℝ) • bracket (bracket X.2 Y.2) Z.2)*Ws
    rw [physical_deck_bracket,physical_deck_bracket,Matrix.mul_smul,Matrix.smul_mul]

#print axioms original_material_deck_lab_tangent
#print axioms original_material_deck_lie_tangent
#print axioms original_material_chart_velocity_deck
#print axioms original_material_deck_pair_invariant
#print axioms original_material_full_gram_deck
#print axioms original_material_curvature_deck
end SAQG.Sections.Gravity.MaterialGramConnection
