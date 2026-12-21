import Foundation.ReverseStressConservation

/-! Original lines 631–650 on an actual totally geodesic embedded
patch, in a supplied compatible auxiliary null chart. The compact
action, actual induced area metric, covariant stress conservation and
ambient embedding equation now use the very same SU(3) field and
physical stress. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1700000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a nondegenerate induced metric, vanishing of the second
fundamental form is the equality of the two induced covariant jets. -/
def actualTotallyGeodesicChart (M : NullTargetMetric E) (X : NullEmbedChart→E)
    (Q : NullTargetMetric NullEmbedChart) : Prop :=
  ∀ p a b, nullEmbedCov M X (fun x=>nullEmbedJet X x b) p a =
    nullEmbedJet X p (Q.conn p a b)

theorem original_total_geodesic_cartan_stress_realization
    (M : NullTargetMetric E) (X : NullEmbedChart→E) (Q : NullTargetMetric NullEmbedChart)
    (hPull : ∀ p,nullEmbedMetricGram M X p=intrinsicNullQ Q p)
    (hGeo : actualTotallyGeodesicChart M X Q)
    (T κ : ℝ) (hT : 0<T) (hκ : 0<κ) (t : C1FaceCoefficients NullEmbedChart)
    (hD : ∀ p,(intrinsicNullQ Q p).det<0)
    (hQ : ∀ p,(intrinsicNullQ Q p).tt<0 ∧ (intrinsicNullQ Q p).ss<0 ∧ (intrinsicNullQ Q p).ts<0)
    (hM : ∀ p,macroDensitizedStress T (intrinsicNullQ Q p) (t.form p)=regularNullAuxiliary)
    (hbar : ∀ p,(t.form p).det*(intrinsicNullQ Q p).det=T^2)
    (hC : ∀ p,originalCovariantStressDivergence Q t.form p=0) :
    ∃ U : SmoothSU3 NullEmbedChart, ∀ p,
      let q := nullEmbedMetricGram M X p
      let Γ := loadedCompactGamma κ q (current U p nullU) (current U p nullV)
      nullEmbedCov M X (fun x=>nullEmbedJet X x nullU) p nullV=0 ∧
      Γ.tt=0 ∧ Γ.ss=0 ∧ Γ.ts=q.ts ∧ Γ.det<0 ∧
      ribbonSheetContravariantStress T q Γ=t.form p ∧
      localCompactFieldCoefficient U ungaugedChart (auxKineticValues T κ Γ)
        ((T*κ)/3) p nullU nullV=0 := by
  have hCD (p : NullEmbedChart) :
      reverseDensitizedDivergence Q (fun x=>macroDensitizedStress T (intrinsicNullQ Q x) (t.form x)) p=0 := by
    rw [original_stress_densitization_conservation T hT.ne' Q t p (hD p),hC p,smul_zero]
  obtain ⟨U,hU⟩ := original_conserved_local_stress_actual_Cartan Q T κ hT hκ
    t.form hD hQ hM hbar hCD
  refine ⟨U,fun p=>?_⟩
  obtain ⟨hUV,hC₁,hC₂,hCross,hLD,hStress,hCompact⟩ := hU p
  dsimp only
  rw [hGeo p nullV nullU,Q.torsionFree p nullV nullU,hUV,hPull]
  exact ⟨map_zero _,hC₁,hC₂,hCross,hLD,hStress,hCompact⟩

#print axioms original_total_geodesic_cartan_stress_realization
end SAQG.Foundation.WessZumino
