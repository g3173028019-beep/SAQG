import Dynamics.MovingShearFirstOptical
import Dynamics.MovingShearLoadReconstruction
import Dynamics.MovingShearAbelInverse

/-! §30.2: the inverted Abel data come from the same physically
normalized loaded optical spectrum, not a posited trial function. -/
namespace SAQG.Full.Dynamics.MovingShearOpticalAbel
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio SAQG.Full.Dynamics.MovingShearGapChart
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Full.Dynamics.MovingShearFirstOptical
open SAQG.Full.Dynamics.MovingShearLoadReconstruction SAQG.Full.Dynamics.MovingShearAbelInverse
open SAQG.Release.MeasuredFirstBranch SAQG.Release.Threshold SAQG.Release.FirstBandProfile
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def sensor (p : ℝ → ℝ) (lo M u : ℝ) : ℝ :=
  8*Real.pi*clampedPairAbsorption p M (lo+4*u)/(M*Real.sqrt (lo+4*u))

theorem original_first_opening_is_abel (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b η : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hη : 0 < η) (hg : ∀ i, η ≤ S.mass i^2)
    (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S)) :
    let lo := edge S x
    let hi := window S B x a b hx
    let Q := mixedExposureShearMeasure S x a b η hx hη hg
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (density R lo) (spectralDensity Q)
    ∀ u ∈ Ioo (0:ℝ) ((hi-lo)/4),
      sensor p lo M u = halfAbel (amplitude S B x hx) u := by
  intro lo hi Q R p u hu
  have hs : lo+4*u ∈ Ioo lo hi := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hLow : 0<lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
  have hLo : 0<lo := by unfold lo edge; positivity
  have hp : p (lo+4*u)=density R lo (lo+4*u) := Set.piecewise_eq_of_mem _ _ _ hs
  unfold sensor clampedPairAbsorption
  rw [hp,density_normalization R lo M (lo+4*u) hLo hs.1,
    show lo+4*u-lo=4*u by ring, firstWindowCut]
  have hS : 0<Real.sqrt (lo+4*u) := Real.sqrt_pos.mpr (hLo.trans hs.1)
  have hEq :
      (∫ t in Ioo (0:ℝ) ((4*u)/4), t*R t/Real.sqrt (4*u-4*t)) =
        halfAbel (amplitude S B x hx) u := by
    rw [halfAbel,← integral_const_mul,show (4*u)/4=u by ring]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hU : u < lowest S (x+min a b)-lowest S x := by
      have hA : hi ≤ edge S (x+min a b) := min_le_left _ _
      unfold lo edge at *
      linarith [hu.2]
    have hG : u < gapAt S B x hx := by
      have hA := original_window_below_other_poles S B x a b hx
      unfold lo edge gapAt at *
      linarith [hu.2]
    have hR := (original_window_ratio_centre S B x a b hx ha hb hv hd t
      ⟨ht.1,ht.2.trans hU⟩ (ht.2.trans hG)).1
    change regularRatio S B.first (lowest S x+t) (lowest S x)=_ at hR
    have hS' : 0<Real.sqrt (u-t) := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
    change t*R t/Real.sqrt (4*u-4*t) = (1/2:ℝ)*(amplitude S B x hx t/Real.sqrt (u-t))
    rw [show 4*u-4*t=4*(u-t) by ring,Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),
      show Real.sqrt (4:ℝ)=2 by norm_num,amplitude,show R t=_ from hR]
    field_simp [hS'.ne']
  rw [hEq]
  field_simp [Real.pi_ne_zero,hM.ne',hS.ne']

theorem original_actual_abel_inversion (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b η : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hη : 0 < η) (hg : ∀ i, η ≤ S.mass i^2)
    (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S)) :
    let lo := edge S x
    let hi := window S B x a b hx
    let Q := mixedExposureShearMeasure S x a b η hx hη hg
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (density R lo) (spectralDensity Q)
    p =ᵐ[volume] spectralDensity Q ∧
    ∀ u ∈ Ioo (0:ℝ) ((hi-lo)/4),
      HasDerivAt (abel (sensor p lo M)) ((Real.pi/2)*amplitude S B x hx u) u := by
  intro lo hi Q R p
  have hA := original_first_opening_is_abel S B M x a b η hM hx ha hb hη hg hv hd
  refine ⟨(original_physical_optical_ratio S B M x a b η hM hx ha hb hη hg hv hd).1,?_⟩
  intro u hu
  let H := (u+(hi-lo)/4)/2
  let A := amplitude S B x hx
  have hH : H < (hi-lo)/4 := by unfold H; linarith [hu.2]
  have huH : u ∈ Ioo (0:ℝ) H := ⟨hu.1,by unfold H; linarith [hu.2]⟩
  have hm : Measurable A := by
    unfold A amplitude centredRatio higherReturn higherReturnSlope
    fun_prop
  have hHg : H < gapAt S B x hx := by
    have hI := original_window_below_other_poles S B x a b hx
    unfold lo edge gapAt at *
    linarith
  have hHw : H < lowest S (x+min a b)-lowest S x := by
    have hI : hi ≤ edge S (x+min a b) := min_le_left _ _
    unfold lo edge at *
    linarith
  have hC : ContinuousOn A (Icc 0 H) := by
    intro t ht
    have hR := (actual_return_derivative S B x hx (ht.2.trans_lt hHg)).continuousAt
    have hR' := (slope_cont_at S B x hx (ht.2.trans_lt hHg)).continuousAt
    have hI : ContinuousAt (fun y : ℝ => y) t := continuousAt_id
    have hD : 0<chartWeight S B x+t^2*higherReturnSlope S x hx t :=
      add_pos_of_pos_of_nonneg (actual_first_projector_pos S B x hx hv hd)
        (mul_nonneg (sq_nonneg _) (original_return_positive S B x hx hv hd (ht.2.trans_lt hHg)).2)
    exact (hI.mul ((continuousAt_const.sub (hI.mul hR)).div
      (continuousAt_const.add ((hI.pow 2).mul hR')) hD.ne')).continuousWithinAt
  have hN (t : ℝ) (ht : t∈Ioo (0:ℝ) H) : 0≤A t :=
    mul_nonneg ht.1.le ((original_window_ratio_centre S B x a b hx ha hb hv hd t
      ⟨ht.1,ht.2.trans hHw⟩ (ht.2.trans hHg)).2.2.1).le
  have hI := original_abel_recovers_amplitude A H u huH hm hC hN
  apply hI.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with y hy
  unfold abel
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change sensor p lo M t/Real.sqrt (y-t)=halfAbel A t/Real.sqrt (y-t)
  have he := hA t ⟨ht.1,ht.2.trans hy.2⟩
  change sensor p lo M t = halfAbel A t at he
  rw [he]

#print axioms original_first_opening_is_abel
#print axioms original_actual_abel_inversion
end
end SAQG.Full.Dynamics.MovingShearOpticalAbel
