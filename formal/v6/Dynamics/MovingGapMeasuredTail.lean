import Dynamics.MovingGapWindow
import Release.MeasuredTimelike
import Release.MeasuredTailCap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Physical high-gap cutoff in §21. The used tail is the actual clamped
input mass measure, not a hypothesized tail of the released inverse. -/
noncomputable section
open Set Filter Topology MeasureTheory SAQG.Quantum
open SAQG.Release.MeasuredTimelike

namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem actual_tail_from_density (S : SpectralPort ι) (x a b δ z C : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2)
    (hz : 8*SAQG.Release.MixedKernelLog.ceilingMass S (x+a+b) < z)
    (hC : 0 ≤ C)
    (hB : ∀ s > z, highWeight (SAQG.Release.MixedKernelLog.ceilingMass S (x+a+b))
        (actualSamples S x a b) s ≤ C) :
    (mixedExposureShearMeasure S x a b δ hx hd hg).mu.real (Ioi z) ≤ C/z := by
  let U := SAQG.Release.MixedKernelLog.ceilingMass S (x+a+b)
  let Q := (mixedExposureShearMeasure S x a b δ hx hd hg).mu
  let W := highWeight U (actualSamples S x a b)
  have hU : 0 < U := by
    have hsum : 0 ≤ ∑ i, S.mass i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    unfold U SAQG.Release.MixedKernelLog.ceilingMass
    linarith
  have hz₀ : 0<z := by change 8*U<z at hz; linarith
  have hs : Ioi z ∩ Ioi (8*U) = Ioi z :=
    inter_eq_left.mpr (fun _ ht => hz.trans ht)
  have hQ : Q (Ioi z) = ∫⁻ s in Ioi z, ENNReal.ofReal (W s/s^2) := by
    calc
      Q (Ioi z) = (Q.restrict (Ioi (8*U))) (Ioi z) := by rw [Measure.restrict_apply measurableSet_Ioi,hs]
      _ = _ := by
        rw [show Q.restrict (Ioi (8*U)) = volume.withDensity (highDensityENNReal U
            (actualSamples S x a b)) from actual_high_density_restrict S x a b δ hx ha hb hd hg,
            withDensity_apply _ measurableSet_Ioi]
        apply lintegral_congr
        exact fun s => highWeight_eq_density hU (actualSamples S x a b) s
  have e (s : ℝ) (hs : 0 < s) : s ^ (-2:ℝ) = (s^2)⁻¹ := by
    rw [Real.rpow_neg hs.le,Real.rpow_two]
  have hInt : IntegrableOn (fun s : ℝ => C*(s^2)⁻¹) (Ioi z) := by
    apply ((integrableOn_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) hz₀).const_mul C).congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a:=z))] with s hs
    rw [e _ (hz₀.trans hs)]
  have hVal : (∫ s in Ioi z, C*(s^2)⁻¹) = C/z := by
    rw [integral_const_mul]
    have R := integral_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num) hz₀
    have E : (∫ s in Ioi z, (s^2)⁻¹) = ∫ s in Ioi z, s^(-2:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      exact fun s hs => (e s (hz₀.trans hs)).symm
    rw [E,R,show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one]
    ring
  have hR : Q (Ioi z) ≤ ENNReal.ofReal (C/z) := by
    rw [hQ,← hVal,ofReal_integral_eq_lintegral_ofReal hInt]
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a:=z))] with s hs
      exact ENNReal.ofReal_le_ofReal (by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (hB s hs) (sq_nonneg s))
    · exact ae_of_all _ (fun _ => mul_nonneg hC (inv_nonneg.mpr (sq_nonneg _)))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hR).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- Unconditional coarse physical cap. The sharp version may use any verified
common-cap bound in the preceding helper without changing the window argument. -/
theorem actual_loaded_tail_bound (S : SpectralPort ι) (x a b δ z : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2)
    (hz : 8*SAQG.Release.MixedKernelLog.ceilingMass S (x+a+b) < z) :
    (mixedExposureShearMeasure S x a b δ hx hd hg).mu.real (Ioi z) ≤ (4*a*b)/z := by
  let U := SAQG.Release.MixedKernelLog.ceilingMass S (x+a+b)
  have hU : 0 < U := by
    have hsum : 0 ≤ ∑ i, S.mass i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    unfold U SAQG.Release.MixedKernelLog.ceilingMass
    linarith
  apply actual_tail_from_density S x a b δ z (4*a*b) hx ha hb hd hg hz (by positivity)
  intro s hs
  have H := (highWeight_bounds hU (actualSamples S x a b) s).2
  rw [actualSamples_area S x a b ha hb,← mul_assoc] at H
  exact H

/-- Sharp leading coefficient with an explicit finite-cutoff correction. -/
theorem actual_loaded_sharp_tail_bound (S : SpectralPort ι) (x a b δ z : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2)
    (hz : 8*SAQG.Release.MixedKernelLog.ceilingMass S (x+a+b) < z) :
    let U := SAQG.Release.MixedKernelLog.ceilingMass S (x+a+b)
    (mixedExposureShearMeasure S x a b δ hx hd hg).mu.real (Ioi z) ≤
      (2*a*b)/(1-4*U/z)/z := by
  let U := SAQG.Release.MixedKernelLog.ceilingMass S (x+a+b)
  have hU : 0 < U := by
    have hsum : 0 ≤ ∑ i, S.mass i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    unfold U SAQG.Release.MixedKernelLog.ceilingMass
    linarith
  change 8*U < z at hz
  have hz₀ : 0 < z := by linarith
  have hden : 0 < 1-4*U/z :=
    sub_pos.2 ((div_lt_one hz₀).2 (by linarith))
  apply actual_tail_from_density S x a b δ z (2*a*b/(1-4*U/z)) hx ha hb hd hg hz (by positivity)
  intro s hs
  have hs₀ : 0 < s := hz₀.trans hs
  have H := SAQG.Release.MeasuredTailCap.highWeight_sharp_cap hU (hz.trans hs) (actualSamples S x a b)
  rw [actualSamples_area S x a b ha hb,← mul_assoc] at H
  have he : 4*U/s ≤ 4*U/z := div_le_div_of_nonneg_left (by positivity) hz₀ hs.le
  exact H.trans (div_le_div_of_nonneg_left (by positivity) hden (by linarith))

/-- Keeping all true channels through z cannot evade the shifted sharp window.
The same measured derivative supplies the coefficient in the denominator. -/
theorem physical_low_side_transfer_window (S : SpectralPort ι)
    (M x x₀ a b δ z : ℝ) (hx : 0 < x) (hl : x < x₀) (hM : 0 < M)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hz : 8*SAQG.Release.MixedKernelLog.ceilingMass S (x+a+b) < z)
    (hKept : pairCM M * (mixedExposureShearMeasure S x a b δ hx.le hd hg).mu.real (Iic z) ≤
      M*guideWorkJ S.dynamics x₀ a b/(4*Real.pi)) :
    let U := SAQG.Release.MixedKernelLog.ceilingMass S (x+a+b)
    let A := pairCM M*measuredGuideLoadMoment S.dynamics x₀ a b δ hd (S.dynamics_gap δ hg) 2
    z < 4*U + (M*a*b/(16*Real.pi^2))/(A*(x₀-x)) := by
  let U := SAQG.Release.MixedKernelLog.ceilingMass S (x+a+b)
  let A := pairCM M*measuredGuideLoadMoment S.dynamics x₀ a b δ hd (S.dynamics_gap δ hg) 2
  let d := x₀-x
  have hU : 0 < U := by
    have hsum : 0 ≤ ∑ i, S.mass i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    unfold U SAQG.Release.MixedKernelLog.ceilingMass
    linarith [hx.le,ha.le,hb.le]
  change 8*U < z at hz
  have hz₀ : 0 < z := by linarith
  have hd₀ : 0 < d := sub_pos.mpr hl
  have hden : 0 < 1-4*U/z :=
    sub_pos.2 ((div_lt_one hz₀).2 (by linarith))
  have hA : 0 < A := by
    let hg' := S.dynamics_gap δ hg
    have H := actual_guide_positive_gap_derivative_exact S.dynamics M x₀ a b δ
      (hx.trans hl) ha hb hd hg'
    obtain ⟨d',hp,H'⟩ := actual_guide_positive_gap_derivative S.dynamics M x₀ a b δ hM
      (hx.trans hl) ha hb hd hg'
    have hE : -A = d' := by
      simpa only [A,hg',neg_mul] using H.deriv.symm.trans H'.deriv
    linarith
  have hAd := mul_pos hA hd₀
  have hT := actual_loaded_sharp_tail_bound S x a b δ z hx.le ha.le hb.le hd hg hz
  have hB : pairCM M*(mixedExposureShearMeasure S x a b δ hx.le hd hg).mu.real (Ioi z) ≤
      (pairCM M*(2*a*b/(1-4*U/z)))/z := by
    convert mul_le_mul_of_nonneg_left hT (pairCM_pos M hM).le using 1
    <;> ring
  have H := actual_low_side_transfer_window S M x x₀ a b δ z _ hx hl hM ha hb hd hg hz₀ hKept hB
  change z < (pairCM M*(2*a*b/(1-4*U/z)))/(A*d) at H
  have H' := (lt_div_iff₀ hAd).1 H
  have Hscaled : z*(A*d) < (pairCM M*(2*a*b))/(1-4*U/z) := H'.trans_eq (by ring)
  have H'' := (lt_div_iff₀ hden).1 Hscaled
  have e : z*(1-4*U/z)=z-4*U := by field_simp [hz₀.ne']
  have Hfin : (z-4*U)*(A*d) < M*a*b/(16*Real.pi^2) := by
    calc
      _ = (z*(A*d))*(1-4*U/z) := by rw [← e]; ring
      _ < pairCM M*(2*a*b) := H''
      _ = _ := by unfold pairCM; ring
  change z < 4*U+(M*a*b/(16*Real.pi^2))/(A*d)
  linarith [(lt_div_iff₀ hAd).2 Hfin]

#print axioms actual_loaded_tail_bound
#print axioms actual_loaded_sharp_tail_bound
#print axioms physical_low_side_transfer_window

end SAQG.Full.Dynamics
