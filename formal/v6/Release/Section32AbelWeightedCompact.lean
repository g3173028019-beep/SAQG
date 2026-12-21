import Release.Section32ActualOpeningAbelC1
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Absorb the Abel endpoint singularity into the actual finite positive
beta-weighted measure. The compact-parameter calculus gives all finite
smoothness orders, in particular C² for the cusp product modulus. -/
namespace SAQG.Release.Section32
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedRatio
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem actual_weighted_abel_average_contDiffOn (R : ℝ→ℝ) (r : ℝ) (P : 0<r)
    (n : ℕ∞) (D : ContDiffOn ℝ n R (Ioo (-r) r)) :
    ContDiffOn ℝ n (FirstBandProfile.average R) (Ioo (-r) r) := by
  let A := Ioo (0:ℝ) 1
  let density : ℝ→ℝ≥0∞ := fun u=>ENNReal.ofReal (Threshold.betaWeight u)
  let μ := volume.withDensity density
  have M : Measurable density := by
    unfold density Threshold.betaWeight
    fun_prop
  have nn (u : ℝ) (U : u∈A) : 0≤Threshold.betaWeight u :=
    div_nonneg U.1.le (Real.sqrt_nonneg _)
  have S : μ A≠⊤ := by
    rw [show μ=volume.withDensity density by rfl,withDensity_apply density measurableSet_Ioo]
    exact ((hasFiniteIntegral_iff_ofReal
      ((ae_restrict_mem (μ:=volume) (s:=A) measurableSet_Ioo).mono nn)).1
      Threshold.beta_weight_integrable.hasFiniteIntegral).ne
  have eq (d : ℝ) :
      (∫ u in A,R (d*u/4) ∂μ)=FirstBandProfile.average R d := by
    rw [show μ=volume.withDensity density by rfl,restrict_withDensity measurableSet_Ioo]
    rw [integral_withDensity_eq_integral_toReal_smul M
      (.of_forall (fun u=>ENNReal.ofReal_lt_top))]
    unfold FirstBandProfile.average
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=A) measurableSet_Ioo] with u U
    change (ENNReal.ofReal (Threshold.betaWeight u)).toReal • R (d*u/4)=_
    rw [ENNReal.toReal_ofReal (nn u U),smul_eq_mul]
  have smooth : ContDiffOn ℝ n (fun p : ℝ×ℝ=>R (p.1*p.2/4))
      (Ioo (-r) r ×ˢ Icc (0:ℝ) 1) := by
    have C : ContDiff ℝ n (fun p : ℝ×ℝ=>p.1*p.2/4) := by fun_prop
    apply D.comp C.contDiffOn
    intro p HP
    have x : |p.1|<r := abs_lt.2 HP.1
    have u : 0≤p.2 ∧ p.2≤1 := HP.2
    apply abs_lt.1
    rw [abs_div,abs_mul,abs_of_nonneg u.1,abs_of_pos (show (0:ℝ)<4 by norm_num)]
    have U := mul_le_of_le_one_right (abs_nonneg p.1) u.2
    linarith
  have Z := ContDiffOn.parametric_integral (μ:=μ) (f:=fun d u=>R (d*u/4))
    isOpen_Ioo isCompact_Icc Ioo_subset_Icc_self smooth S
  rw [← funext eq]
  exact Z

theorem original_measured_abel_factor_every_finite_order
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0≤x)
    (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) (n : ℕ) :
    ContDiffAt ℝ n (FirstBandProfile.average
      (fun h=>regularRatio S B.first (lowest S x+h) (lowest S x))) 0 := by
  let R : ℝ→ℝ := fun h=>regularRatio S B.first (lowest S x+h) (lowest S x)
  have H : ContDiffAt ℝ ∞ R 0 := original_actual_opening_ratio_smooth S B x hx hv hd
  obtain ⟨U,UN,UC⟩ := H.contDiffOn (m:=n) (by simp) (by simp)
  obtain ⟨ε,E,EE⟩ := Metric.mem_nhds_iff.1 UN
  have sub : Ioo (-ε) ε⊆U := by
    intro t T
    apply EE
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  exact ((actual_weighted_abel_average_contDiffOn R ε E n (UC.mono sub)) 0
    ⟨by linarith,E⟩).contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith,E⟩)

#print axioms actual_weighted_abel_average_contDiffOn
#print axioms original_measured_abel_factor_every_finite_order
end
end SAQG.Release.Section32
