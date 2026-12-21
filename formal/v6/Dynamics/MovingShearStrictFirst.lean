import Dynamics.MovingShearFirstOptical

/-! Strict first-band pair-versus-transmitted-pole discrepancy in the
actual optical rates (not just pointwise in the contact integrand). -/
namespace SAQG.Full.Dynamics.MovingShearStrictFirst
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio SAQG.Full.Dynamics.Section16PoleOnset
open SAQG.Full.Dynamics.MovingShearBeta SAQG.Full.Dynamics.MovingShearGapChart
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Full.Dynamics.MovingShearFirstOptical
open SAQG.Release.Threshold SAQG.Release.FirstBandProfile
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 950000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem actual_unit_window_beta_strict (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ ξ∈Ioo (0:ℝ) 1, 0<f ξ ∧ f ξ<1) :
    0<(3/4:ℝ)*(∫ ξ in Ioo (0:ℝ) 1, betaWeight ξ*f ξ) ∧
      (3/4:ℝ)*(∫ ξ in Ioo (0:ℝ) 1, betaWeight ξ*f ξ)<1 := by
  let Z := Ioo (0:ℝ) 1
  let μ := volume.restrict Z
  let F := fun ξ => betaWeight ξ*f ξ
  have hM : Measurable F := (show Measurable betaWeight by unfold betaWeight; fun_prop).mul hf
  have hSupp : ∀ᵐ ξ ∂μ, ξ∈Z := ae_restrict_mem measurableSet_Ioo
  have hPos (ξ : ℝ) (hξ : ξ∈Z) : 0<betaWeight ξ :=
    div_pos hξ.1 (Real.sqrt_pos.mpr (sub_pos.mpr hξ.2))
  have hB (ξ : ℝ) (hξ : ξ∈Z) : 0<F ξ ∧ F ξ<betaWeight ξ :=
    ⟨mul_pos (hPos ξ hξ) (hb ξ hξ).1, mul_lt_of_lt_one_right (hPos ξ hξ) (hb ξ hξ).2⟩
  have hInt : Integrable F μ := by
    refine beta_weight_integrable.mono' hM.aestronglyMeasurable ?_
    filter_upwards [hSupp] with ξ hξ
    rw [Real.norm_of_nonneg (hB ξ hξ).1.le]
    exact (hB ξ hξ).2.le
  have hμ : 0<μ Z := by
    unfold μ Z
    rw [Measure.restrict_apply measurableSet_Ioo,inter_self,Real.volume_Ioo]
    norm_num
  have hSub : Z⊆Function.support F := fun ξ hξ => (hB ξ hξ).1.ne'
  have hSub' : Z⊆Function.support (fun ξ => betaWeight ξ-F ξ) :=
    fun ξ hξ => (sub_pos.mpr (hB ξ hξ).2).ne'
  have hIntPos := (integral_pos_iff_support_of_nonneg_ae
    (hSupp.mono fun ξ hξ => (hB ξ hξ).1.le) hInt).2 (hμ.trans_le (measure_mono hSub))
  have hIntPos' := (integral_pos_iff_support_of_nonneg_ae
    (hSupp.mono fun ξ hξ => (sub_pos.mpr (hB ξ hξ).2).le) (beta_weight_integrable.sub hInt)).2
      (hμ.trans_le (measure_mono hSub'))
  rw [integral_sub beta_weight_integrable hInt] at hIntPos'
  change 0<(∫ ξ in Ioo (0:ℝ) 1, betaWeight ξ)-(∫ ξ, F ξ ∂μ) at hIntPos'
  rw [beta_weight_mass] at hIntPos'
  exact ⟨mul_pos (by norm_num) hIntPos, by linarith⟩

theorem original_actual_pair_strictly_below_pole_at_first_band (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b η : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hη : 0<η)
    (hg : ∀ i, η≤S.mass i^2) (hw : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) :
    let lo := edge S x
    let hi := window S B x a b hx
    let Q := mixedExposureShearMeasure S x a b η hx hη hg
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (density R lo) (spectralDensity Q)
    ∀ s ∈ Ioo lo hi, 0<clampedPairAbsorption p M s ∧
      clampedPairAbsorption p M s<poleTraceDensity S M x a b hx ha.le hb.le s := by
  intro lo hi Q R p s hs
  have hL : 0<lo := by unfold lo edge; rw [lowest_eq S x hx]; have := (loadedPort S x hx).positive (firstIndex S x hx); positivity
  have hδ : 0<s-lo := sub_pos.mpr hs.1
  have hCap : (s-lo)/4≤gapAt S B x hx := by
    have H := hs.2.le.trans (original_window_below_other_poles S B x a b hx)
    unfold lo edge gapAt at *; linarith
  have hW : (s-lo)/4≤lowest S (x+min a b)-lowest S x := by
    have H := hs.2.le.trans (show hi≤edge S (x+min a b) from min_le_left _ _)
    unfold lo edge at *; linarith
  let f := fun ξ => centredRatio S B x hx ((s-lo)*ξ/4)
  have hF : Measurable f := by unfold f centredRatio higherReturn higherReturnSlope; fun_prop
  have hFB (ξ : ℝ) (hξ : ξ∈Ioo (0:ℝ) 1) : 0<f ξ ∧ f ξ<1 := by
    have ht : 0<(s-lo)*ξ/4 := div_pos (mul_pos hδ hξ.1) (by norm_num)
    have hh : (s-lo)*ξ/4<(s-lo)/4 := by linarith [mul_lt_mul_of_pos_left hξ.2 hδ]
    exact (original_window_ratio_centre S B x a b hx ha hb hw hd _
      ⟨ht,hh.trans_le hW⟩ (hh.trans_le hCap)).2.2
  have hPole : 0<poleTraceDensity S M x a b hx ha.le hb.le s := by
    rw [original_transmitted_pole_formula S B M x a b s hx ha hb hs]
    change 0<literalPoleOpening lo M (s-lo)
    unfold literalPoleOpening
    positivity
  have H := actual_unit_window_beta_strict f hF hFB
  have hEq := (original_physical_optical_ratio S B M x a b η hM hx ha hb hη hg hw hd).2 s hs
  change clampedPairAbsorption p M s/poleTraceDensity S M x a b hx ha.le hb.le s =
    (3/4)*(∫ ξ in Ioo (0:ℝ) 1, betaWeight ξ*f ξ) at hEq
  rw [← hEq] at H
  exact ⟨(div_pos_iff_of_pos_right hPole).1 H.1,(div_lt_one hPole).1 H.2⟩

#print axioms original_actual_pair_strictly_below_pole_at_first_band
end
end SAQG.Full.Dynamics.MovingShearStrictFirst
