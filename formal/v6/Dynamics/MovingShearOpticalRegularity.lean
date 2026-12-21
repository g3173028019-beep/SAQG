import Dynamics.MovingShearFirstOptical
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The actual normalized first-window optical amplitude has all
finite derivatives, including at the removable lower edge. The
singular beta weight is a fixed finite measure, not differentiated. -/
namespace SAQG.Full.Dynamics.MovingShearOpticalRegularity
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio SAQG.Full.Dynamics.Section16PoleOnset
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Full.Dynamics.MovingShearGapChart
open SAQG.Full.Dynamics.MovingShearBeta SAQG.Full.Dynamics.MovingShearFirstOptical
open SAQG.Release.MeasuredFirstBranch SAQG.Release.Threshold SAQG.Release.FirstBandProfile
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_centred_ratio_smooth_at (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0≤x) (hw : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S))
    (n : ℕ) (h : ℝ) (hh : h<gapAt S B x hx) :
    ContDiffAt ℝ n (centredRatio S B x hx) h := by
  have hQ : 0<chartWeight S B x := actual_first_projector_pos S B x hx hw hd
  have hS : 0≤higherReturnSlope S x hx h := (original_return_positive S B x hx hw hd hh).2
  have hD : 0<chartWeight S B x+h^2*higherReturnSlope S x hx h :=
    add_pos_of_pos_of_nonneg hQ (mul_nonneg (sq_nonneg _) hS)
  have hR : ContDiffAt ℝ n (higherReturn S x hx) h := by
    unfold higherReturn
    apply ContDiffAt.sum
    intro i hi
    exact contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id)
      (return_denom_pos S B x hx hh i (Finset.mem_erase.mp hi).1).ne'
  have hT : ContDiffAt ℝ n (higherReturnSlope S x hx) h := by
    unfold higherReturnSlope
    apply ContDiffAt.sum
    intro i hi
    exact contDiffAt_const.div ((contDiffAt_const.sub contDiffAt_id).pow 2)
      (pow_ne_zero _ (return_denom_pos S B x hx hh i (Finset.mem_erase.mp hi).1).ne')
  exact (contDiffAt_const.sub (contDiffAt_id.mul hR)).div
    (contDiffAt_const.add ((contDiffAt_id.pow 2).mul hT)) hD.ne'

def normalizedProfile (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0≤x) (d : ℝ) : ℝ :=
  (3/4)*∫ ξ in Ioo (0:ℝ) 1, betaWeight ξ*centredRatio S B x hx (d*ξ/4)

theorem actual_normalized_profile_smooth (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0≤x) (hw : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S))
    (n : ℕ) :
    ContDiffOn ℝ n (normalizedProfile S B x hx) (Iio (4*gapAt S B x hx)) := by
  let E := Iio (4*gapAt S B x hx)
  let Z := Ioo (0:ℝ) 1
  let K := Icc (0:ℝ) 1
  let w := fun ξ => ENNReal.ofReal (betaWeight ξ)
  let μ := volume.withDensity w
  have hβ : Measurable betaWeight := by unfold betaWeight; fun_prop
  have hwM : Measurable w := hβ.ennreal_ofReal
  have hBx : ∀ᵐ ξ ∂volume.restrict Z, 0≤betaWeight ξ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun ξ hξ => div_nonneg hξ.1.le (Real.sqrt_nonneg _)
  have hMu : μ Z≠⊤ := by
    unfold μ
    rw [withDensity_apply w measurableSet_Ioo]
    exact (lintegral_ofReal_ne_top_iff_integrable hβ.aestronglyMeasurable hBx).2 beta_weight_integrable
  let f := fun d ξ => centredRatio S B x hx (d*ξ/4)
  have hMap : ContDiff ℝ n (fun p : ℝ×ℝ => p.1*p.2/4) := by fun_prop
  have hf : ContDiffOn ℝ n (Function.uncurry f) (E ×ˢ K) := by
    intro p hp
    have h1 : p.1 ∈ E := hp.1
    have h2 : p.2 ∈ K := hp.2
    have hG := actual_gapAt_pos S B x hx hw hd
    have hh : p.1*p.2/4 < gapAt S B x hx := by
      by_cases h : 0≤p.1
      · have hm := mul_le_mul_of_nonneg_left h2.2 h
        change p.1<4*gapAt S B x hx at h1
        linarith
      · exact (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) h2.1) (by norm_num)).trans_lt hG
    exact ((actual_centred_ratio_smooth_at S B x hx hw hd n _ hh).comp p hMap.contDiffAt).contDiffWithinAt
  have hI : ContDiffOn ℝ n (fun d => ∫ ξ in Z, f d ξ ∂μ) E :=
    hf.parametric_integral isOpen_Iio isCompact_Icc Ioo_subset_Icc_self hMu
  have hEq (d : ℝ) : (∫ ξ in Z, f d ξ ∂μ) =
      ∫ ξ in Z, betaWeight ξ*centredRatio S B x hx (d*ξ/4) := by
    unfold μ
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hwM
      (.of_forall fun _ => ENNReal.ofReal_lt_top) (f d) measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [hBx] with ξ hξ
    change (w ξ).toReal • f d ξ = _
    rw [show (w ξ).toReal=betaWeight ξ from ENNReal.toReal_ofReal hξ]
    rfl
  have H := ContDiffOn.const_smul (3/4:ℝ) hI
  refine H.congr ?_
  intro d _
  unfold normalizedProfile
  rw [hEq d,smul_eq_mul]

theorem actual_normalized_profile_at_zero (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0≤x) (hw : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) :
    normalizedProfile S B x hx 0=1 := by
  have hQ := (actual_first_projector_pos S B x hx hw hd).ne'
  unfold normalizedProfile centredRatio
  simp only [zero_mul,zero_div,zero_pow (by norm_num : (2:ℕ)≠0),sub_zero,add_zero,div_self hQ,mul_one]
  rw [beta_weight_mass]
  norm_num

/-- The smooth extension is the actual physical, same-body clamped
pair/pole ratio on the whole open window. -/
theorem actual_normalized_profile_on_physical_window (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b η : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hη : 0 < η) (hg : ∀ i, η ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i)
    (hDist : Function.Injective (baseGap S)) :
    let lo := edge S x
    let hi := window S B x a b hx
    let Q := mixedExposureShearMeasure S x a b η hx hη hg
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (density R lo) (spectralDensity Q)
    ∀ d ∈ Ioo (0:ℝ) (hi-lo),
      clampedPairAbsorption p M (lo+d) =
        literalPoleOpening lo M d * normalizedProfile S B x hx d := by
  intro lo hi Q R p d hd
  have hs : lo+d ∈ Ioo lo hi := ⟨by linarith [hd.1],by linarith [hd.2]⟩
  have hP := original_transmitted_pole_formula S B M x a b (lo+d) hx ha hb hs
  have hR := (original_physical_optical_ratio S B M x a b η hM hx ha hb hη hg hv hDist).2 (lo+d) hs
  change clampedPairAbsorption p M (lo+d)/poleTraceDensity S M x a b hx ha.le hb.le (lo+d) = _ at hR
  rw [hP,show lo+d-edge S x=d by change lo+d-lo=d; ring] at hR
  have hLo : 0<lo := by
    unfold lo edge
    rw [lowest_eq S x hx]
    have := (loadedPort S x hx).positive (firstIndex S x hx)
    positivity
  have hN : 0 < literalPoleOpening lo M d := by
    have hp : 0<d := hd.1
    unfold literalPoleOpening
    positivity
  exact ((div_eq_iff hN.ne').mp hR).trans (mul_comm _ _)

#print axioms actual_centred_ratio_smooth_at
#print axioms actual_normalized_profile_smooth
#print axioms actual_normalized_profile_at_zero
#print axioms actual_normalized_profile_on_physical_window
end
end SAQG.Full.Dynamics.MovingShearOpticalRegularity
