import S09Limit
import CK.HistoryTargetPullback

/-! Obtain the two measured time readouts and the unchanged spatial rows
from a single actual history with the specified Cauchy data and the
ordinary temporal CK equation on the cut. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Sections.Gravity.MaterialGramProjection
open Matrix
namespace Launch
variable {p : ChartParameters} (b : Launch p)
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Actual unprojected cut data with the time equation in coordinates,
in the chosen (t,x,z,y) order. -/
structure NativeCut (r : Reference) (n : ℕ) (ζ y e : ℝ)
    (X : H → MI) (q : H) (d : Fin 4 → H) : Prop where
  analytic : AnalyticAt ℝ X q
  point : X q = b.q
  velocity : fderiv ℝ X q (d 0) = b.v e
  space : ∀ i : Fin 3, fderiv ℝ X q (d i.succ) = b.s i
  mixed : ∀ i : Fin 3, fderiv ℝ (fderiv ℝ X) q (d 0) (d i.succ) = b.m i e
  spatial : ∀ i j : Fin 3, fderiv ℝ (fderiv ℝ X) q (d i.succ) (d j.succ) = 0
  ck : fderiv ℝ (fderiv ℝ X) q (d 0) (d 0) =
    solvedOrdinaryCK p (b.jet e) (sourceTemporalHarmonicForcing p r n e ζ y quiet)
      (quietPhysicalSeed r 2 y)

theorem native_forms (r : Reference) (n : ℕ) (ζ y e : ℝ)
    (X : H → MI) (q : H) (d : Fin 4 → H) (cut : b.NativeCut r n ζ y e X q d)
    (hD : (offsetDecodedMatrix p b.q).det ≠ 0) :
    let F := movingLaboratory p ∘ X
    let U := movingU p ∘ X
    let Ui := movingInv p ∘ X
    AnalyticFieldAt F U Ui q ∧
    secondForm F U Ui (d 0) (d 0) q = b.drive r n ζ y e ∧
    (∀ i : Fin 3, secondForm F U Ui (d 0) (d i.succ) q = b.M i e) ∧
    (∀ i j : Fin 3, secondForm F U Ui (d i.succ) (d j.succ) q =
      actualLowerSpatial p (b.jet 0) i j) := by
  intro F U Ui
  have A : field p (X q) := cut.point.symm ▸ b.hF
  have J := fun i j => target_second_form_of_actual_history_pullback (d i) (d j) cut.analytic A
  refine ⟨analytic_material_field_pulled_back cut.analytic A, ?_, ?_, ?_⟩
  · have ht := J 0 0
    rw [cut.ck,cut.velocity,cut.point] at ht
    exact ht.trans (solved_CK_coordinate_conversion p (b.jet e) _ _ b.hF hD)
  · intro i
    have hi := J 0 i.succ
    rw [cut.mixed,cut.velocity,cut.space,cut.point] at hi
    exact hi
  · intro i j
    have hij := J i.succ j.succ
    rw [cut.spatial,cut.space,cut.space,cut.point] at hij
    exact hij

theorem native_physical_limit (r : Reference) (n : ℕ) (ζ y : ℝ)
    (hr : b.q = temporalQuietRing 0 y)
    (hD : (offsetDecodedMatrix p b.q).det ≠ 0) (hj : AnalyticCKJetAt b.jet 0)
    (hM : AnalyticAt ℝ (movingActualMark p) (b.q,b.s 2))
    (hd : (analyticCKMatrix p (b.jet 0) (quietPhysicalSeed r 2 y)).det ≠ 0)
    (E : Fin 3 → Tangent) (hE : ∀ i, targetPair p.κ (E i) (N p b.q) = 0)
    (h₀ : ∀ i, targetPair p.κ (E i) (b.seed r y 0) = if i=0 then 1 else 0)
    (h₁ : ∀ i, targetPair p.κ (E i) (b.seed r y 1) = if i=1 then 1 else 0)
    (α β c₁ c₂ η : ℝ) (X Z : Mat3) (hα : α≠0) (hβ : β≠0)
    (hL : (actualHarmonicGradientTemplate (sourceLeadingMixedHarmonic n c₁ c₂ η y)
      X Z α⁻¹ β⁻¹).det ≠ 0)
    (hRate : b.mixedJet E =
      actualHarmonicGradientTemplate (sourceLeadingMixedHarmonic n c₁ c₂ η y)
        X Z α⁻¹ β⁻¹ * actualSourceGradientMatrix α β)
    (Xh : ℝ → H → MI) (q : H) (d : Fin 4→H) (A : ℝ→Fin 9→Tangent)
    (stationary : ∀ i j, targetPair p.κ (b.V 0) (actualLowerSpatial p (b.jet 0) i j)=0)
    (normal : ∀ a i j, targetPair p.κ (E a) (actualLowerSpatial p (b.jet 0) i j)=0)
    (hcut : ∀ᶠ e in 𝓝[≠] (0:ℝ),
      b.NativeCut r n ζ y e (Xh e) q d ∧
      (actualMaterialNineNormalMatrix p.κ (movingLaboratory p ∘ Xh e)
        (movingU p ∘ Xh e) (movingInv p ∘ Xh e) q d (A e)).det ≠ 0 ∧
      (∀ i, A e (Fin.natAdd 6 i) = b.corrected (E i) e)) :
    Tendsto (fun e => actualSourceMixedTimeCoefficients
      (actualMaterialMissingArray p.κ (movingLaboratory p ∘ Xh e)
        (movingU p ∘ Xh e) (movingInv p ∘ Xh e) q d (A e))) (𝓝[≠] (0:ℝ))
      (𝓝 (finiteGradientTimeSolve (sourceLeadingMixedHarmonic n c₁ c₂ η y)
        X Z (sourceLeadingTimeForcing n ζ y) (α⁻¹,β⁻¹))) := by
  apply b.physical_limit r n ζ y hr hD hj hM hd E hE h₀ h₁ α β c₁ c₂ η X Z hα hβ hL hRate
    (fun e => movingLaboratory p ∘ Xh e) (fun e => movingU p ∘ Xh e)
    (fun e => movingInv p ∘ Xh e) q d A
  filter_upwards [hcut] with e Hc
  obtain ⟨F,tt,ti,ij⟩ := b.native_forms r n ζ y e (Xh e) q d Hc.1 hD
  refine ⟨F,Hc.2.1,?_,Hc.2.2,tt,ti⟩
  intro a i j
  rw [Hc.2.2,ij]
  unfold corrected
  rw [original_actual_corrected_normal_keeps_spatial_rows _ _ _ _ _ _ (stationary i j)]
  exact normal a i j

#print axioms native_forms
#print axioms native_physical_limit
end Launch
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
