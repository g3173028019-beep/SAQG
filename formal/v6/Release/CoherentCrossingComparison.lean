import Release.RecordBandOptics
import Release.Angular

/-! §34 physical interface. The proposed record profile is integrated
against the same exact released spectrum. Any comparison to measured
coherent production is an independent visible premise, never obtained
from an isolated exchange or inferred from the scalar linear response. -/
namespace SAQG.Release.MeasuredCrossingBand
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.RecordBandOptics
open SAQG.Release.Crossing SAQG.Release.Angular
open Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 1050000

/-- Coherent comparison only on the measured band. This must be justified
independently for a full crossed amplitude, by the actual coherent
transition; the isolated exchange formula does not supply this hypothesis. -/
def CoherentDominance (d : HardData (volume : Measure ℝ)) (Q : PositiveShearMeasure)
    (p : ℝ → ℝ) (M lo : ℝ) : Prop :=
  ∀ᵐ s ∂(volume.restrict d.band), elasticProfile Q p M lo s ≤ d.w.record s

def unitBandWeight (Q : PositiveShearMeasure) (p : ℝ → ℝ) (lo : ℝ) (B : Set ℝ) : ℝ :=
  ∫ s in B, weightedProfile Q p 1 lo s

theorem unit_scaled_band_integral (Q : PositiveShearMeasure) (p : ℝ → ℝ)
    (M lo : ℝ) (B : Set ℝ) (hM : 0 < M) :
    (∫ s in B, weightedProfile Q p M lo s) = unitBandWeight Q p lo B/M := by
  simp_rw [weightedProfile_copy_scale Q p M lo _ hM]
  rw [integral_div]
  rfl

theorem model_band_below_measured (d : HardData (volume : Measure ℝ))
    (Q : PositiveShearMeasure) (p : ℝ → ℝ) (M lo : ℝ) (hM : 0 < M)
    (hI : IntegrableOn (weightedProfile Q p 1 lo) d.band)
    (hCoherent : CoherentDominance d Q p M lo) :
    unitBandWeight Q p lo d.band/M ≤ d.Brec := by
  have hModel : IntegrableOn (weightedProfile Q p M lo) d.band := by
    apply (hI.div_const M).congr
    exact .of_forall fun s => (weightedProfile_copy_scale Q p M lo s hM).symm
  have hIrec := d.production.mono_set d.band_subset
  have hp (s : ℝ) (hs : s ∈ Ici d.r) : 0 ≤ recordDensity d.w d.band s := by
    apply div_nonneg _ (mul_nonneg Real.pi_pos.le (pow_nonneg (d.r_pos.le.trans hs) _))
    unfold Set.indicator
    split
    · exact d.w.record_nonneg s
    · exact le_rfl
  have hLocal : ∀ᵐ s ∂(volume.restrict d.band),
      weightedProfile Q p M lo s ≤ recordDensity d.w d.band s := by
    have hCo : ∀ᵐ s ∂(volume.restrict d.band), elasticProfile Q p M lo s ≤ d.w.record s := hCoherent
    filter_upwards [hCo,ae_restrict_mem d.band_meas] with s hc hs
    have hpos : 0 < s := d.r_pos.trans_le (d.band_subset hs)
    rw [← elastic_weight_exact Q p M lo s hpos.ne',recordDensity,indicator_of_mem hs,massDen]
    exact div_le_div_of_nonneg_right hc (mul_nonneg Real.pi_pos.le (pow_nonneg hpos.le _))
  have h₁ := integral_mono_ae hModel hIrec hLocal
  have h₂ := setIntegral_mono_set d.production
    ((ae_restrict_iff' measurableSet_Ici).2 (.of_forall hp))
    (.of_forall d.band_subset)
  rw [← unit_scaled_band_integral Q p M lo d.band hM]
  exact h₁.trans h₂

/-- §34 finite-energy bound with the actual linear-spectrum optical model
inserted only through measured coherent dominance. The signed hard
transfer identity and separated remainder remain in HardData. -/
theorem finite_crossing_from_coherent_model (d : HardData (volume : Measure ℝ))
    (Q : PositiveShearMeasure) (p : ℝ → ℝ) (M lo Smax : ℝ) (hM : 0 < M) (hs : d.r < Smax)
    (hI : IntegrableOn (weightedProfile Q p 1 lo) d.band)
    (hCoherent : CoherentDominance d Q p M lo) :
    (∫ s in Icc d.r Smax, spinFourDensity d.w s) ≥
      6*unitBandWeight Q p lo d.band/M-|d.remainder|-d.Ar/Smax := by
  have H := finite_band_requirement d Smax hs
  have hB := model_band_below_measured d Q p M lo hM hI hCoherent
  calc
    _ ≤ 6*d.Brec-|d.remainder|-d.Ar/Smax := by
      rw [mul_div_assoc]
      linarith
    _ ≤ _ := H

/-- Exact finite-copy consequence: if the full hard moment satisfies the
stated a₀/M upper bound, an Smax independent of M yields 3B₁/M minus
the actual remainder. The little-o control is a separate premise. -/
theorem fixed_upper_crossing_from_coherent_model (d : HardData (volume : Measure ℝ))
    (Q : PositiveShearMeasure) (p : ℝ → ℝ) (M lo Smax a₀ : ℝ) (hM : 0 < M) (hs : d.r < Smax)
    (hI : IntegrableOn (weightedProfile Q p 1 lo) d.band)
    (hB : 0 < unitBandWeight Q p lo d.band)
    (hCoherent : CoherentDominance d Q p M lo) (hA : d.Ar ≤ a₀/M)
    (hFixed : a₀/(3*unitBandWeight Q p lo d.band) ≤ Smax) :
    (∫ s in Icc d.r Smax, spinFourDensity d.w s) ≥
      3*unitBandWeight Q p lo d.band/M-|d.remainder| := by
  let B₁ := unitBandWeight Q p lo d.band
  have hs0 : 0 < Smax := d.r_pos.trans hs
  have H := finite_crossing_from_coherent_model d Q p M lo Smax hM hs hI hCoherent
  have hA₀ : a₀ ≤ Smax*(3*B₁) := (div_le_iff₀ (mul_pos (by norm_num) hB)).mp hFixed
  have hTail : d.Ar/Smax ≤ 3*B₁/M := by
    calc
      _ ≤ (a₀/M)/Smax := (div_le_div_iff_of_pos_right hs0).mpr hA
      _ = (a₀/Smax)/M := by simp only [div_eq_mul_inv]; ring
      _ ≤ (3*B₁)/M := (div_le_div_iff_of_pos_right hM).mpr
        ((div_le_iff₀ hs0).mpr (by simpa only [mul_comm Smax] using hA₀))
  change _ ≥ 3*B₁/M-|d.remainder|
  have hEq : 6*B₁/M = 2*(3*B₁/M) := by ring
  change _ ≥ 6*B₁/M-|d.remainder|-d.Ar/Smax at H
  rw [hEq] at H
  linarith

#print axioms unit_scaled_band_integral
#print axioms model_band_below_measured
#print axioms finite_crossing_from_coherent_model
#print axioms fixed_upper_crossing_from_coherent_model
end
end SAQG.Release.MeasuredCrossingBand
