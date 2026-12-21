import Dynamics.MovingShearUVMeasuredDifference
import Dynamics.Section16LoadedPoles
import Release.MeasuredContinuumPositive

/-! Original true quiet window on the same pair and compliance spectra. -/
namespace SAQG.Full.Dynamics.MovingShearUVEarlyQuiet
open SAQG.Quantum MeasureTheory Set Filter
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.Section16LoadedPoles
open SAQG.Full.Dynamics.LoadedSecular
open SAQG.Release.MeasuredAllTimelike SAQG.Release.MeasuredContinuumPositive
open MovingShearUVMeasuredDifference Section16PoleDensityMeasure
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 660000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_quiet_gap_edges (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0≤x) (hB : 0<S.w B.second) :
    4*lowest S x<4*(guideF S.dynamics 0+x) := by
  rw [guideF_matches S.dynamics 0 le_rfl,S.dynamics_T]
  have F := actual_pole_edge_strict S B x hx hB
  exact F.1.trans_lt F.2

theorem original_uv_early_true_positive (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (hv : ∀ i, 0<S.w i)
    (hD : Function.Injective (baseGap S)) :
    ∀ᵐ s ∂volume.restrict (Ioo (4*lowest S x) (4*(guideF S.dynamics 0+x))),
      0<originalSignedShear S x a b δ hd hg s := by
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  let _ : IsFiniteMeasure P.mu := P.finite
  let D := actualClampedDensityENNReal S x a b
  have MD : Measurable D := actualClampedDensity_measurable S x a b
  have H : (∫⁻ s, D s)≠∞ := by
    have E : P.mu=volume.withDensity D := actual_mixed_measure_density S x a b δ hx hd hg
    have Q : P.mu univ=∫⁻ s, D s := by rw [E,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [← Q]
    exact measure_ne_top P.mu univ
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (ae_lt_top MD H)] with s hs hT
  have A : 0<D s := actual_clamped_density_pos_above S x a b s hx ha hb hv hD hs.1
  have Q := original_compliance_density_quiet S x a b δ s hd hg hs.2.le
  unfold originalSignedShear
  rw [Q,ENNReal.toReal_zero,sub_zero]
  exact div_pos (ENNReal.toReal_pos A.ne' hT.ne) (by norm_num)

#print axioms original_quiet_gap_edges
#print axioms original_uv_early_true_positive
end
end SAQG.Full.Dynamics.MovingShearUVEarlyQuiet
