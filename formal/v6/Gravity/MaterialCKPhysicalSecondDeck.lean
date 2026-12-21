import Gravity.MaterialCKPhysicalDeckRows
import Gravity.MaterialCKRegisteredCircle

/-! Derive covariance of the true raised second forms by differentiating
the exact source deck relation along an ordinary native line. This
supplies the seam transport of the spatial normal-reading tensors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank (bracket)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.MaterialExterior (originalRegisteredOffsetTwist)
attribute [local irreducible] movingLaboratory movingU movingInv targetVelocity

private theorem deck_ad_mul (A B : M3) : (Ws*A*Ws)*(Ws*B*Ws)=Ws*(A*B)*Ws := by
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc Ws Ws,source_return_involutive,Matrix.one_mul]

private theorem deck_ad_bracket (A B : M3) :
    bracket (Ws*A*Ws) (Ws*B*Ws)=Ws*(bracket A B)*Ws := by
  unfold bracket
  rw [deck_ad_mul,deck_ad_mul,Matrix.mul_sub,Matrix.sub_mul]

theorem original_material_second_form_deck
    (p : ChartParameters) (q u v : MovingInput)
    (h : ∀ᶠ s in 𝓝 (0:ℝ),
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (straight q u s) ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p)
        (straight (registeredDeck q) (registeredDeckRate u) s)) :
    secondForm (movingLaboratory p) (movingU p) (movingInv p)
      (registeredDeckRate u) (registeredDeckRate v) (registeredDeck q)=
      physicalDeckTangent (secondForm (movingLaboratory p) (movingU p) (movingInv p) u v q) := by
  let A := targetVelocity (movingLaboratory p) (movingU p) (movingInv p) v
  let B := targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (registeredDeckRate v)
  have hf := h.self_of_nhds
  have hq : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q := by
    simpa only [straight,zero_smul,add_zero] using hf.1
  have hQ : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (registeredDeck q) := by
    simpa only [straight,zero_smul,add_zero] using hf.2
  have hd₁ := quiet_native_straight_deriv q u
  have hd₂ := quiet_native_straight_deriv (registeredDeck q) (registeredDeckRate u)
  have hA : AnalyticTangent A q := targetVelocity_analytic hq.lab hq.compact hq.inverse v
  have hB : AnalyticTangent B (registeredDeck q) :=
    targetVelocity_analytic hQ.lab hQ.compact hQ.inverse (registeredDeckRate v)
  have hT : (fun s=>B (straight (registeredDeck q) (registeredDeckRate u) s)) =ᶠ[𝓝 (0:ℝ)]
      fun s=>physicalDeckTangent (A (straight q u s)) := by
    filter_upwards [h] with s hs
    rw [←registered_deck_on_line] at hs ⊢
    exact original_material_chart_velocity_deck p (straight q u s) v hs.1 hs.2
  have hlab (i : Fin 5) : fderiv ℝ (fun a=>(B a).1 i) (registeredDeck q) (registeredDeckRate u)=
      fderiv ℝ (fun a=>(A a).1 i) q u := by
    have h₁ := (hA.1 i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd₁
      (by simp [straight])
    have h₂ := (hB.1 i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd₂
      (by simp [straight])
    have he : (fun s=>(B (straight (registeredDeck q) (registeredDeckRate u) s)).1 i) =ᶠ[𝓝 (0:ℝ)]
        fun s=>(A (straight q u s)).1 i := by
      filter_upwards [hT] with s hs
      change B (straight (registeredDeck q) (registeredDeckRate u) s)=
        physicalDeckTangent (A (straight q u s)) at hs
      rw [hs]
      rfl
    exact h₂.unique (h₁.congr_of_eventuallyEq he)
  have hcomp : fderiv ℝ (fun a=>(B a).2) (registeredDeck q) (registeredDeckRate u)=
      Ws * fderiv ℝ (fun a=>(A a).2) q u * Ws := by
    have h₁ := hA.2.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd₁ (by simp [straight])
    have h₂ := hB.2.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd₂ (by simp [straight])
    have he : (fun s=>(B (straight (registeredDeck q) (registeredDeckRate u) s)).2) =ᶠ[𝓝 (0:ℝ)]
        fun s=>Ws*(A (straight q u s)).2*Ws := by
      filter_upwards [hT] with s hs
      change B (straight (registeredDeck q) (registeredDeckRate u) s)=
        physicalDeckTangent (A (straight q u s)) at hs
      rw [hs]
      rfl
    exact h₂.unique (((h₁.const_mul Ws).mul_const Ws).congr_of_eventuallyEq he)
  have hb : (B (registeredDeck q)).2=Ws*(A q).2*Ws := by
    have hh : B (registeredDeck q)=physicalDeckTangent (A q) :=
      original_material_chart_velocity_deck p q v hq hQ
    rw [hh]
    rfl
  apply Prod.ext
  · funext i
    exact hlab i
  · change compactCovRate (lieRate (movingU p) (movingInv p) (registeredDeckRate u)
      (registeredDeck q)) (B (registeredDeck q)).2
      (fderiv ℝ (fun a=>(B a).2) (registeredDeck q) (registeredDeckRate u))=
      Ws*compactCovRate (lieRate (movingU p) (movingInv p) u q) (A q).2
        (fderiv ℝ (fun a=>(A a).2) q u)*Ws
    rw [original_material_deck_lie_tangent p q u hq.compact.differentiableAt hQ.compact.differentiableAt,
      hb,hcomp,compactCovRate,compactCovRate,deck_ad_bracket,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

#print axioms original_material_second_form_deck
end SAQG.Sections.Gravity.MaterialGramConnection
