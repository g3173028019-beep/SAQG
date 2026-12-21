import Dynamics.MovingGapMeasuredTail

/-! §21 exact high-s inertia density and integrated tail, from the actual
clamped spectrum (not from the released inverse response). -/
namespace SAQG.Full.Dynamics
open Set Filter MeasureTheory SAQG.Quantum
open SAQG.Release.MeasuredTimelike
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1000000

private theorem kernelTail (z : ℝ) (hz : 0<z) :
    IntegrableOn (fun s : ℝ => (s^2)⁻¹) (Ioi z) ∧
    (∫ s in Ioi z, (s^2)⁻¹) = z⁻¹ := by
  have hpow (s : ℝ) (hs : 0<s) : s^(-2:ℝ)=(s^2)⁻¹ := by
    rw [Real.rpow_neg hs.le,Real.rpow_two]
  have e : (fun s : ℝ => s^(-2:ℝ)) =ᵐ[volume.restrict (Ioi z)] fun s => (s^2)⁻¹ := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=z))] with s hs
    exact hpow s (hz.trans hs)
  refine ⟨(integrableOn_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) hz).congr e,?_⟩
  rw [integral_congr_ae e.symm, integral_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) hz,
    show (-2:ℝ)+1 = -1 by norm_num, Real.rpow_neg_one]
  ring

private theorem weighted_kernel_tail_limit (W : ℝ → ℝ) (C B : ℝ)
    (hW : Measurable W) (hWB : ∀ s, 0≤W s ∧ W s≤B)
    (hl : Tendsto W atTop (𝓝 C)) :
    Tendsto (fun z => z*(∫ s in Ioi z, W s / s^2)) atTop (𝓝 C) := by
  have hB : 0≤B := (hWB 0).1.trans (hWB 0).2
  have hi (z : ℝ) (hz : 0<z) : IntegrableOn (fun s => W s/s^2) (Ioi z) := by
    refine ((kernelTail z hz).1.const_mul B).mono'
      ((hW.div (by fun_prop)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun s => by
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hWB s).1 (sq_nonneg _)),← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hWB s).2 (sq_nonneg _)
  have eval (z A : ℝ) (hz : 0<z) :
      z*(∫ s in Ioi z, A*(s^2)⁻¹) = A := by
    rw [integral_const_mul,(kernelTail z hz).2]
    field_simp [hz.ne']
  apply tendsto_order.2
  constructor
  · intro a ha
    let A := (a+C)/2
    have hAC : A<C := by dsimp [A]; linarith
    obtain ⟨z₀,hz₀⟩ := eventually_atTop.1 (hl.eventually (Ioi_mem_nhds hAC))
    filter_upwards [eventually_gt_atTop (max z₀ 0)] with z hz
    have hz' : 0<z := (le_max_right _ _).trans_lt hz
    have hm : (∫ s in Ioi z, A*(s^2)⁻¹) ≤ ∫ s in Ioi z,W s/s^2 := by
      refine integral_mono_ae ((kernelTail z hz').1.const_mul A) (hi z hz') ?_
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=z))] with s hs
      have hh : A<W s := hz₀ s (((le_max_left _ _).trans_lt hz).trans hs).le
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hh.le (sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_left hm hz'.le
    rw [eval z A hz'] at hh
    exact (show a<A by dsimp [A]; linarith).trans_le hh
  · intro a ha
    let A := (a+C)/2
    have hCA : C<A := by dsimp [A]; linarith
    obtain ⟨z₀,hz₀⟩ := eventually_atTop.1 (hl.eventually (Iio_mem_nhds hCA))
    filter_upwards [eventually_gt_atTop (max z₀ 0)] with z hz
    have hz' : 0<z := (le_max_right _ _).trans_lt hz
    have hm : (∫ s in Ioi z,W s/s^2) ≤ ∫ s in Ioi z,A*(s^2)⁻¹ := by
      refine integral_mono_ae (hi z hz') ((kernelTail z hz').1.const_mul A) ?_
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=z))] with s hs
      have hh : W s<A := hz₀ s (((le_max_left _ _).trans_lt hz).trans hs).le
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hh.le (sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_left hm hz'.le
    rw [eval z A hz'] at hh
    exact hh.trans_lt (show A<a by dsimp [A]; linarith)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_loaded_density_and_inertia_tail (S : SpectralPort ι) (M x a b d : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ i, d≤S.mass i^2) :
    let U := SAQG.Release.MixedKernelLog.ceilingMass S (x+a+b)
    let W := highWeight U (actualSamples S x a b)
    let Q := (mixedExposureShearMeasure S x a b d hx hd hg).mu
    Tendsto (fun s => s^2*(pairCM M*(W s/s^2))) atTop
      (𝓝 (M*a*b/(16*Real.pi^2))) ∧
    Tendsto (fun z => z*(pairCM M*Q.real (Ioi z))) atTop
      (𝓝 (M*a*b/(16*Real.pi^2))) := by
  intro U W Q
  have hU : 0<U := by
    have hs : 0 ≤ ∑ i, S.mass i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    unfold U SAQG.Release.MixedKernelLog.ceilingMass
    linarith
  have hW : Tendsto W atTop (𝓝 (2*(a*b))) := by
    simpa only [actualSamples_area S x a b ha.le hb.le] using
      highWeight_tendsto hU (actualSamples S x a b)
  have hCM : pairCM M*(2*(a*b)) = M*a*b/(16*Real.pi^2) := by unfold pairCM; ring
  constructor
  · rw [← hCM]
    refine (hW.const_mul (pairCM M)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    field_simp [(show 0<s from hs).ne']
  · rw [← hCM]
    have hh := weighted_kernel_tail_limit W (2*(a*b)) (4*(a*b))
      (highWeight_measurable U (actualSamples S x a b))
      (fun s => by simpa only [actualSamples_area S x a b ha.le hb.le] using
        (highWeight_bounds hU (actualSamples S x a b) s)) hW
    refine (hh.const_mul (pairCM M)).congr' ?_
    filter_upwards [eventually_gt_atTop (8*U)] with z hz
    have hQ : Q.real (Ioi z) = ∫ s in Ioi z, W s/s^2 := by
      have hsubset : Ioi z ⊆ Ioi (8*U) := fun s hs => hz.trans hs
      have hrestrict : Q (Ioi z) = (Q.restrict (Ioi (8*U))) (Ioi z) := by
        rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_left.mpr hsubset]
      unfold Measure.real
      rw [hrestrict,show Q.restrict (Ioi (8*U)) =
        volume.withDensity (highDensityENNReal U (actualSamples S x a b)) from
          actual_high_density_restrict S x a b d hx ha.le hb.le hd hg,
        withDensity_apply _ measurableSet_Ioi]
      rw [← integral_toReal
        ((highDensity_measurable U (actualSamples S x a b)).aemeasurable)]
      · apply integral_congr_ae
        exact ae_of_all _ fun s => by
          change (highDensityENNReal U (actualSamples S x a b) s).toReal = W s/s^2
          rw [highWeight_eq_density hU, ENNReal.toReal_ofReal
            (div_nonneg (highWeight_bounds hU (actualSamples S x a b) s).1 (sq_nonneg _))]
      · exact ae_of_all _ fun s => by rw [highWeight_eq_density hU]; exact ENNReal.ofReal_lt_top
    rw [hQ]
    ring

#print axioms actual_loaded_density_and_inertia_tail
end
end SAQG.Full.Dynamics
