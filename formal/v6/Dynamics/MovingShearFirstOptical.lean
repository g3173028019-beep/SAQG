import Dynamics.MovingShearGapChart
import Dynamics.MovingShearBeta
import Dynamics.Section16PoleOnset
import Release.MeasuredFirstOpening

/-! §30.1 (pw:window, pw:ratio). Exact optical normalization and strict
disagreement against the original transmitted pole, throughout the
literal physical window (not merely some sufficiently small band). -/
namespace SAQG.Full.Dynamics.MovingShearFirstOptical
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio SAQG.Full.Dynamics.Section16PoleOnset
open SAQG.Full.Dynamics.MovingShearBeta SAQG.Full.Dynamics.MovingShearGapChart
open SAQG.Release.MeasuredFirstBranch SAQG.Release.MeasuredFirstOpening
open SAQG.Release.Threshold SAQG.Release.FirstBandProfile
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1150000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def edge (S : SpectralPort ι) (x : ℝ) : ℝ := 4*lowest S x

def window (S : SpectralPort ι) (B : BaseFirstTwo S) (x a b : ℝ) (hx : 0 ≤ x) : ℝ :=
  min (edge S (x+min a b))
    ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2)

theorem original_window_below_other_poles (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b : ℝ) (hx : 0 ≤ x) :
    window S B x a b hx ≤ 4*(loadedPort S x hx).mass (secondIndex S B x hx) := by
  let t := (loadedPort S x hx).mass (secondIndex S B x hx)
  have ht : 0<t := (loadedPort S x hx).positive _
  have H : lowest S x ≤ t := by rw [lowest_eq S x hx]; exact firstIndex_min S x hx _
  have hs := Real.sqrt_le_sqrt H
  have hS : 0 ≤ Real.sqrt (lowest S x)+Real.sqrt t := by positivity
  have hLe : Real.sqrt (lowest S x)+Real.sqrt t ≤ 2*Real.sqrt t := by linarith
  have hP := pow_le_pow_left₀ hS hLe 2
  have hEq : (2*Real.sqrt t)^2=4*t := by rw [mul_pow,Real.sq_sqrt ht.le]; norm_num
  rw [hEq] at hP
  exact (min_le_right _ _).trans hP

/-- On this exact window the four-corner original trace really is its
unshifted lower term, so there is no arbitrary comparison baseline. -/
theorem original_transmitted_pole_formula (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b s : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hs : s ∈ Ioo (edge S x) (window S B x a b hx)) :
    poleTraceDensity S M x a b hx ha.le hb.le s = literalPoleOpening (edge S x) M (s-edge S x) := by
  have hl : 0 < lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
  have hPos : 0<s := (by unfold edge; positivity : 0 < edge S x).trans hs.1
  have hsp : edge S x < s := hs.1
  have hCap := hs.2.le.trans (original_window_below_other_poles S B x a b hx)
  have hsNear : s ≤ edge S (x+min a b) := hs.2.le.trans (min_le_left _ _)
  have hA : s ≤ edge S (x+a) := hsNear.trans (by
    unfold edge
    exact mul_le_mul_of_nonneg_left (lowest_monotone S (add_nonneg hx (le_min ha.le hb.le))
      (by linarith [min_le_left a b])) (by norm_num))
  have hB : s ≤ edge S (x+b) := hsNear.trans (by
    unfold edge
    exact mul_le_mul_of_nonneg_left (lowest_monotone S (add_nonneg hx (le_min ha.le hb.le))
      (by linarith [min_le_right a b])) (by norm_num))
  have hAB : s ≤ edge S (x+a+b) := hA.trans (by
    unfold edge
    exact mul_le_mul_of_nonneg_left
      (lowest_monotone S (add_nonneg hx ha.le) (le_add_of_nonneg_right hb.le)) (by norm_num))
  have hOne : traceWeight S x hx s = phi s (lowest S x) := by
    unfold traceWeight
    rw [Finset.sum_eq_single (firstIndex S x hx), ← lowest_eq S x hx]
    · intro i _ hi
      exact phi_zero _ _ hPos
        (hCap.trans (mul_le_mul_of_nonneg_left ((secondIndex_spec S B x hx).2 i hi) (by norm_num)))
    · simp
  rw [poleTraceDensity,hOne,traceWeight_below _ _ _ _ hPos hA,
    traceWeight_below _ _ _ _ hPos hB,traceWeight_below _ _ _ _ hPos hAB,
    phi_open _ _ hPos hsp]
  have he : (s-edge S x)^((3:ℝ)/2) = (s-edge S x)*Real.sqrt (s-edge S x) := by
    rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add (sub_pos.mpr hsp),Real.rpow_one,Real.sqrt_eq_rpow]
  change M*(0+Real.sqrt s/(96*Real.pi)*(s-edge S x)^((3:ℝ)/2)-0-0) = _
  rw [he,literalPoleOpening,show edge S x+(s-edge S x)=s by ring]
  ring

theorem original_physical_optical_ratio (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i)
    (hDist : Function.Injective (baseGap S)) :
    let lo := edge S x
    let hi := window S B x a b hx
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (density R lo) (spectralDensity Q)
    p =ᵐ[volume] spectralDensity Q ∧
    ∀ s ∈ Ioo lo hi,
      clampedPairAbsorption p M s / poleTraceDensity S M x a b hx ha.le hb.le s =
        (3/4:ℝ) * ∫ ξ in Ioo (0:ℝ) 1, betaWeight ξ*centredRatio S B x hx ((s-lo)*ξ/4) := by
  intro lo hi Q R p
  obtain ⟨_,hp,_,_⟩ := actual_first_edge_observables S B M x a b δ hM hx ha hb hd hg hv hDist
  refine ⟨hp,?_⟩
  intro s hs
  have hL : 0<lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
  have hLo : 0<lo := by unfold lo edge; positivity
  have hD : 0<s-lo := sub_pos.mpr hs.1
  have hp' : p s = density R lo s := Set.piecewise_eq_of_mem _ _ _ hs
  have hρ : clampedPairAbsorption p M s=clampedPairAbsorption (density R lo) M s := by
    unfold clampedPairAbsorption; rw [hp']
  rw [hρ,original_transmitted_pole_formula S B M x a b s hx ha hb hs]
  nth_rw 1 [← show lo+(s-lo)=s by ring]
  rw [original_first_profile_pole_ratio R lo M (s-lo) hLo hM hD]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro ξ hξ
  have he : 0<(s-lo)*ξ/4 := div_pos (mul_pos hD hξ.1) (by norm_num)
  have hlt : (s-lo)*ξ/4 < (s-lo)/4 := by linarith [mul_lt_mul_of_pos_left hξ.2 hD]
  have hS : s ≤ edge S (x+min a b) := hs.2.le.trans (min_le_left _ _)
  have hS' : (s-lo)/4 ≤ lowest S (x+min a b)-lowest S x := by unfold lo edge at *; linarith
  have hT : s ≤ 4*(loadedPort S x hx).mass (secondIndex S B x hx) :=
    hs.2.le.trans (original_window_below_other_poles S B x a b hx)
  have hT' : (s-lo)/4 ≤ gapAt S B x hx := by unfold lo edge gapAt; linarith
  change betaWeight ξ * R ((s-lo)*ξ/4) =
    betaWeight ξ * centredRatio S B x hx ((s-lo)*ξ/4)
  exact congrArg (fun v : ℝ => betaWeight ξ*v)
    (original_window_ratio_centre S B x a b hx ha hb hv hDist _
      ⟨he,hlt.trans_le hS'⟩ (hlt.trans_le hT')).1

#print axioms original_window_below_other_poles
#print axioms original_transmitted_pole_formula
#print axioms original_physical_optical_ratio
end
end SAQG.Full.Dynamics.MovingShearFirstOptical
