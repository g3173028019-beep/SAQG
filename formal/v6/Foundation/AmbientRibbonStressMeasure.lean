import Foundation.LoadedWeakNormalization
import Foundation.LoadedCompactEuler
import Foundation.NullEmbeddingChart
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! Long manuscript 571–589: the actual finite-component pushforward of
volume-weighted ribbon stress as signed Borel measures. The ambient
Dirac is the genuine normalized Dirac measure. No spacetime field
equation or smeared regularizing delta is imposed. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

abbrev StressSpacetime := Fin 4 → ℝ
abbrev StressCovariant := Matrix (Fin 4) (Fin 4) ℝ

noncomputable def ambientStressPair (H : StressCovariant) (u v : StressSpacetime) : ℝ :=
  ∑ i, ∑ j, H i j*u i*v j

noncomputable def ambientStressPullback (H : StressSpacetime → StressCovariant)
    (X : NullEmbedChart → StressSpacetime) (p : NullEmbedChart) : Sym2 ℝ :=
  let u := nullEmbedJet X p nullU
  let v := nullEmbedJet X p nullV
  ⟨ambientStressPair (H (X p)) u u,ambientStressPair (H (X p)) u v,ambientStressPair (H (X p)) v v⟩

noncomputable def ambientRibbonGamma (κ : ℝ) (g : StressSpacetime → StressCovariant)
    (X : NullEmbedChart → StressSpacetime) (U : SmoothSU3 NullEmbedChart) (p : NullEmbedChart) : Sym2 ℝ :=
  loadedCompactGamma κ (ambientStressPullback g X p) (current U p nullU) (current U p nullV)

noncomputable def ambientRibbonStressComponent (T κ : ℝ)
    (g : StressSpacetime → StressCovariant) (X : NullEmbedChart → StressSpacetime)
    (U : SmoothSU3 NullEmbedChart) (i j : Fin 4) (p : NullEmbedChart) : ℝ :=
  let Γ := ambientRibbonGamma κ g X U p
  let u := nullEmbedJet X p nullU
  let v := nullEmbedJet X p nullV
  (T/Real.sqrt (-Γ.det))*(Γ.ss*u i*u j-Γ.ts*(u i*v j+v i*u j)+Γ.tt*v i*v j)

theorem ambientStressPair_cont {Q : Type*} [TopologicalSpace Q]
    (H : Q → StressCovariant) (u v : Q → StressSpacetime)
    (hH : Continuous H) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun p => ambientStressPair (H p) (u p) (v p)) := by
  unfold ambientStressPair
  fun_prop

theorem ambientStressPullback_cont (H : StressSpacetime → StressCovariant) (hH : Continuous H)
    (X : NullEmbedChart → StressSpacetime) (hX : ContDiff ℝ 2 X) :
    Continuous (fun p => (ambientStressPullback H X p).tt) ∧
    Continuous (fun p => (ambientStressPullback H X p).ts) ∧
    Continuous (fun p => (ambientStressPullback H X p).ss) := by
  have hU := (nullEmbedJet_contDiff X hX nullU).continuous
  have hV := (nullEmbedJet_contDiff X hX nullV).continuous
  have hg := hH.comp hX.continuous
  exact ⟨ambientStressPair_cont _ _ _ hg hU hU,
    ambientStressPair_cont _ _ _ hg hU hV,ambientStressPair_cont _ _ _ hg hV hV⟩

theorem ambientRibbonGamma_cont (κ : ℝ) (g : StressSpacetime → StressCovariant) (hg : Continuous g)
    (X : NullEmbedChart → StressSpacetime) (hX : ContDiff ℝ 2 X) (U : SmoothSU3 NullEmbedChart) :
    Continuous (fun p => (ambientRibbonGamma κ g X U p).tt) ∧
    Continuous (fun p => (ambientRibbonGamma κ g X U p).ts) ∧
    Continuous (fun p => (ambientRibbonGamma κ g X U p).ss) := by
  obtain ⟨h0,h1,h2⟩ := ambientStressPullback_cont g hg X hX
  have hL := current_contDiff_one U nullU
  have hR := current_contDiff_one U nullV
  exact ⟨h0.add (continuous_const.mul (cutTracePair_contDiff_regular hL hL).continuous),
    h1.add (continuous_const.mul (cutTracePair_contDiff_regular hL hR).continuous),
    h2.add (continuous_const.mul (cutTracePair_contDiff_regular hR hR).continuous)⟩

theorem ambientRibbonGamma_det_cont (κ : ℝ) (g : StressSpacetime → StressCovariant) (hg : Continuous g)
    (X : NullEmbedChart → StressSpacetime) (hX : ContDiff ℝ 2 X) (U : SmoothSU3 NullEmbedChart) :
    Continuous (fun p => (ambientRibbonGamma κ g X U p).det) := by
  obtain ⟨h0,h1,h2⟩ := ambientRibbonGamma_cont κ g hg X hX U
  exact (h0.mul h2).sub (h1.mul h1)

theorem ambientRibbonStressComponent_contOn (T κ : ℝ)
    (g : StressSpacetime → StressCovariant) (hg : Continuous g)
    (X : NullEmbedChart → StressSpacetime) (hX : ContDiff ℝ 2 X)
    (U : SmoothSU3 NullEmbedChart) (S : Set NullEmbedChart)
    (hS : ∀ p ∈ S, (ambientRibbonGamma κ g X U p).det < 0) (i j : Fin 4) :
    ContinuousOn (ambientRibbonStressComponent T κ g X U i j) S := by
  obtain ⟨h0,h1,h2⟩ := ambientRibbonGamma_cont κ g hg X hX U
  have hD := ambientRibbonGamma_det_cont κ g hg X hX U
  have hR : Continuous (fun p => Real.sqrt (-(ambientRibbonGamma κ g X U p).det)) :=
    Real.continuous_sqrt.comp hD.neg
  have hRn : ∀ p ∈ S, Real.sqrt (-(ambientRibbonGamma κ g X U p).det) ≠ 0 :=
    fun p hp => (Real.sqrt_pos.2 (neg_pos.mpr (hS p hp))).ne'
  let u (p : NullEmbedChart) := nullEmbedJet X p nullU
  let v (p : NullEmbedChart) := nullEmbedJet X p nullV
  have hu := (nullEmbedJet_contDiff X hX nullU).continuous
  have hv := (nullEmbedJet_contDiff X hX nullV).continuous
  have ui : Continuous (fun p => u p i) := (continuous_apply i).comp hu
  have uj : Continuous (fun p => u p j) := (continuous_apply j).comp hu
  have vi : Continuous (fun p => v p i) := (continuous_apply i).comp hv
  have vj : Continuous (fun p => v p j) := (continuous_apply j).comp hv
  exact (continuous_const.continuousOn.div hR.continuousOn hRn).mul
    ((((h2.mul ui).mul uj).sub (h1.mul ((ui.mul vj).add (vi.mul uj)))).add ((h0.mul vi).mul vj)).continuousOn

noncomputable def ambientRibbonStressMeasure (T κ : ℝ) (g : StressSpacetime → StressCovariant)
    (X : NullEmbedChart → StressSpacetime) (U : SmoothSU3 NullEmbedChart)
    (S : Set NullEmbedChart) (i j : Fin 4) : SignedMeasure StressSpacetime :=
  (((volume : Measure NullEmbedChart).restrict S).withDensityᵥ
    (ambientRibbonStressComponent T κ g X U i j)).map X

theorem ambientRibbonStressMeasure_is_pushforward (T κ : ℝ)
    (g : StressSpacetime → StressCovariant) (hg : Continuous g)
    (X : NullEmbedChart → StressSpacetime) (hX : ContDiff ℝ 2 X)
    (U : SmoothSU3 NullEmbedChart) (S : Set NullEmbedChart) (hS : IsCompact S)
    (hD : ∀ p ∈ S, (ambientRibbonGamma κ g X U p).det < 0)
    (i j : Fin 4) (D : Set StressSpacetime) (hDset : MeasurableSet D) :
    ambientRibbonStressMeasure T κ g X U S i j D =
      ∫ p in S ∩ X ⁻¹' D, ambientRibbonStressComponent T κ g X U i j p := by
  have hx : Measurable X := hX.continuous.measurable
  have hM : MeasurableSet (X ⁻¹' D) := hx hDset
  have hI : IntegrableOn (ambientRibbonStressComponent T κ g X U i j) S (volume : Measure NullEmbedChart) :=
    (ambientRibbonStressComponent_contOn T κ g hg X hX U S hD i j).integrableOn_compact hS
  rw [ambientRibbonStressMeasure,VectorMeasure.map_apply _ hx hDset,withDensityᵥ_apply hI hM,
    Measure.restrict_restrict hM,inter_comm]

theorem ambientRibbonStressComponent_contract (T κ : ℝ) (g : StressSpacetime → StressCovariant)
    (X : NullEmbedChart → StressSpacetime) (U : SmoothSU3 NullEmbedChart)
    (H : StressSpacetime → StressCovariant) (p : NullEmbedChart)
    (hH : ∀ i j, H (X p) i j = H (X p) j i) :
    (∑ i, ∑ j, ambientRibbonStressComponent T κ g X U i j p * H (X p) i j) =
      (T/Real.sqrt (-(ambientRibbonGamma κ g X U p).det))*
        auxiliaryCofactor (ambientRibbonGamma κ g X U p) (ambientStressPullback H X p) := by
  simp only [ambientRibbonStressComponent,ambientStressPullback,auxiliaryCofactor,ambientStressPair,
    Fin.sum_univ_four,hH 1 0,hH 2 0,hH 2 1,hH 3 0,hH 3 1,hH 3 2]
  ring

noncomputable def ambientRibbonStressTest (T κ : ℝ) (g : StressSpacetime → StressCovariant)
    (X : NullEmbedChart → StressSpacetime) (U : SmoothSU3 NullEmbedChart)
    (S : Set NullEmbedChart) (H : StressSpacetime → StressCovariant) : ℝ :=
  ∫ p in S, ∑ i, ∑ j, ambientRibbonStressComponent T κ g X U i j p*
    ∫ x, H x i j ∂Measure.dirac (X p)

theorem ambientRibbonStressTest_dirac_pairing (T κ : ℝ) (g : StressSpacetime → StressCovariant)
    (X : NullEmbedChart → StressSpacetime) (U : SmoothSU3 NullEmbedChart)
    (S : Set NullEmbedChart) (H : StressSpacetime → StressCovariant) :
    ambientRibbonStressTest T κ g X U S H =
      ∫ p in S, ∑ i, ∑ j, ambientRibbonStressComponent T κ g X U i j p*H (X p) i j := by
  simp only [ambientRibbonStressTest,integral_dirac]

#print axioms ambientRibbonStressMeasure_is_pushforward
#print axioms ambientRibbonStressComponent_contract

end SAQG.Foundation.WessZumino
