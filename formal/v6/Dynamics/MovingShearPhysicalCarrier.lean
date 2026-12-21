import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Dynamics.MovingShearOpticalRegularity
import Dynamics.MovingShearEdgeOptical
import Dynamics.MovingShearHarmonic


/- Exact hoisted proof source: MovingShearSmoothDivision.lean; SHA256 3b632b771a4c0e615726f2f9af0be2836629617b21a7b237f88a958caf59edf7 -/


/-! Smooth removable divided difference on the true first-window
energy chart, built as an average of the derivative. -/
namespace SAQG.Full.Dynamics.MovingShearSmoothDivision
open MeasureTheory Set Filter
open scoped Topology ENNReal Interval ContDiff
noncomputable section
set_option maxHeartbeats 950000

def smoothSlope (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ u in Ioo (0:ℝ) 1, deriv f (s*u)

private theorem mul_mem_below (cap s u : ℝ) (hc : 0<cap) (hs : s<cap) (hu : u∈Icc (0:ℝ) 1) :
    s*u<cap := by
  by_cases h : 0≤s
  · exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu.2 h : s*u≤s).trans_lt hs
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hu.1).trans_lt hc

theorem actual_smooth_slope_all_orders (f : ℝ → ℝ) (cap : ℝ) (hc : 0<cap)
    (hf : ContDiffOn ℝ ∞ f (Iio cap)) (n : ℕ) :
    ContDiffOn ℝ n (smoothSlope f) (Iio cap) := by
  let G := fun (s u : ℝ) => deriv f (s*u)
  have hd : ContDiffOn ℝ ∞ (deriv f) (Iio cap) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).1 hf).2
  have hS : ContDiffOn ℝ n (Function.uncurry G) (Iio cap ×ˢ Icc (0:ℝ) 1) := by
    intro p hp
    have h : p.1*p.2<cap := mul_mem_below cap p.1 p.2 hc hp.1 hp.2
    have hd' := ((contDiffOn_infty.1 hd n) _ h).contDiffAt (Iio_mem_nhds h)
    have hG : ContDiff ℝ n (fun p : ℝ×ℝ => p.1*p.2) := by fun_prop
    exact (hd'.comp p hG.contDiffAt).contDiffWithinAt
  exact hS.parametric_integral isOpen_Iio isCompact_Icc Ioo_subset_Icc_self (by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

theorem actual_smooth_slope_exact (f : ℝ → ℝ) (cap s : ℝ) (hc : 0<cap) (hs : s<cap)
    (hf : ContDiffOn ℝ ∞ f (Iio cap)) :
    f s-f 0=s*smoothSlope f s := by
  have hd : ContDiffOn ℝ ∞ (deriv f) (Iio cap) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).1 hf).2
  have hC : ContinuousOn (fun u : ℝ => s*deriv f (s*u)) (Icc (0:ℝ) 1) := by
    apply ContinuousOn.const_mul
    exact hd.continuousOn.comp (by fun_prop) (fun u hu => mul_mem_below cap s u hc hs hu)
  have hDeriv (u : ℝ) (hu : u∈uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => f (s*t)) (s*deriv f (s*u)) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have h := mul_mem_below cap s u hc hs hu
    have hF := (hf (s*u) h).contDiffAt (Iio_mem_nhds h)
    have H := (hF.differentiableAt (by simp)).hasDerivAt.comp u ((hasDerivAt_id u).const_mul s)
    simpa only [Function.comp_def,id_eq,mul_one,one_mul,mul_comm] using H
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    (hC.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    integral_const_mul,mul_one,mul_zero] at H
  exact H.symm

theorem actual_smooth_slope_zero (f : ℝ → ℝ) : smoothSlope f 0=deriv f 0 := by
  unfold smoothSlope
  simp only [zero_mul,setIntegral_const,Measure.real,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,
    ENNReal.toReal_one,one_smul]

#print axioms actual_smooth_slope_all_orders
#print axioms actual_smooth_slope_exact
#print axioms actual_smooth_slope_zero
end
end SAQG.Full.Dynamics.MovingShearSmoothDivision

/- Exact hoisted proof source: MovingShearPhysicalWindowTime.lean; SHA256 0814a02aecf633fe58e4637ec118e6fdbcd766bdf4bc697caa38ef2df87e4aad -/


/-! §30 (pw:time): construction and exact normalization of the actual
smooth compact pair and pair-minus-pole amplitudes in frequency excess.
The large-time asymptotic is a separate oscillatory theorem. -/
namespace SAQG.Full.Dynamics.MovingShearPhysicalWindowTime
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio SAQG.Full.Dynamics.Section16PoleOnset
open SAQG.Full.Dynamics.MovingShearGapChart SAQG.Full.Dynamics.MovingShearOpticalRegularity
open SAQG.Full.Dynamics.MovingShearFirstOptical SAQG.Full.Dynamics.MovingShearBeta
open SAQG.Full.Dynamics.MovingShearSmoothDivision SAQG.Release.MeasuredFirstBranch
open SAQG.Release.FirstBandProfile
open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1400000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def delta (freq u : ℝ) : ℝ := u*(2*freq+u)
def frequency (freq u : ℝ) : ℝ := (freq+u)^2

def pairPart (P χ : ℝ → ℝ) (M freq u : ℝ) : ℝ :=
  (-M/(96*Real.pi^2))*χ (frequency freq u)*(freq+u)*(2*freq+u)^((3:ℝ)/2)*P (delta freq u)

def differencePart (P χ : ℝ → ℝ) (M freq u : ℝ) : ℝ :=
  (-M/(96*Real.pi^2))*χ (frequency freq u)*(freq+u)*(2*freq+u)^((3:ℝ)/2)*
    (2*freq+u)*smoothSlope P (delta freq u)

private theorem delta_ch (freq u : ℝ) : frequency freq u-freq^2=delta freq u := by
  unfold frequency delta; ring

private theorem frequency_mono (freq : ℝ) (hfreq : 0<freq) :
    StrictMonoOn (frequency freq) (Ici 0) := by
  intro u hu v hv huv
  unfold frequency
  exact pow_lt_pow_left₀ (by linarith : freq+u<freq+v)
    (by linarith [show 0≤u from hu]) (by norm_num : (2:ℕ)≠0)

theorem original_frequency_change (freq U : ℝ) (hfreq : 0<freq) (hU : 0<U) (F : ℝ → ℝ) :
    (∫ s in Ioo (freq^2) (frequency freq U), F s) =
       ∫ u in Ioo (0:ℝ) U, 2*(freq+u)*F (frequency freq u) := by
  have hD (y : ℝ) (_ : y∈Ioo (0:ℝ) U) :
      HasDerivWithinAt (frequency freq) (2*(freq+y)) (Ioo 0 U) y := by
    have H := ((hasDerivAt_id y).const_add freq).pow 2
    apply HasDerivAt.hasDerivWithinAt
    convert H using 1
    · rfl
    · norm_num
  have hM := frequency_mono freq hfreq
  have hI : frequency freq '' Ioo (0:ℝ) U=Ioo (freq^2) (frequency freq U) := by
    have hC : Continuous (frequency freq) := by unfold frequency; fun_prop
    have h₀ : frequency freq 0=freq^2 := by simp [frequency]
    ext s
    constructor
    · rintro ⟨u,hu,rfl⟩
      have H := hM (show 0∈Ici (0:ℝ) from mem_Ici.mpr le_rfl) (show u∈Ici (0:ℝ) from hu.1.le) hu.1
      rw [h₀] at H
      exact ⟨H,hM hu.1.le hU.le hu.2⟩
    · intro hs
      have H : s ∈ Icc (frequency freq 0) (frequency freq U) := by rw [h₀]; exact Ioo_subset_Icc_self hs
      obtain ⟨u,hu,hE⟩ := intermediate_value_Icc hU.le hC.continuousOn H
      refine ⟨u,⟨?_,?_⟩,hE⟩
      · apply hu.1.lt_of_ne
        intro hz
        rw [← hz,h₀] at hE
        exact hs.1.ne hE
      · apply hu.2.lt_of_ne
        intro hz
        rw [hz] at hE
        exact hs.2.ne hE.symm
  have hsub : Ioo (0:ℝ) U ⊆ Ici 0 := fun y hy => mem_Ici.mpr hy.1.le
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hD (hM.mono hsub).injOn F
  rw [hI] at H
  rw [H]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have h₀ : 0<2*(freq+u) := by linarith [hu.1]
  change |2*(freq+u)| • F (frequency freq u)=_
  rw [abs_of_pos h₀,smul_eq_mul]

private theorem delta_rpow (freq u : ℝ) (hfreq : 0<freq) (hu : 0<u) :
    delta freq u*Real.sqrt (delta freq u)=u^((3:ℝ)/2)*(2*freq+u)^((3:ℝ)/2) := by
  have hb : 0<2*freq+u := by positivity
  rw [← Real.mul_rpow hu.le hb.le]
  have hp : 0<delta freq u := mul_pos hu hb
  change delta freq u*Real.sqrt (delta freq u)=(delta freq u)^((3:ℝ)/2)
  rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hp,Real.rpow_one,Real.sqrt_eq_rpow]

/-- Exact pair and pair-minus-pole physical integrands in positive
frequency excess. The file supplies the actual small-energy coefficient
to an independent oscillatory theorem; no time asymptotic is assumed. -/
theorem original_measured_time_amplitude_pointwise (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b η freq u : ℝ) (χ : ℝ → ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hη : 0<η)
    (hg : ∀ i, η≤S.mass i^2) (hw : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S))
    (hfreq : 0<freq) (he : freq^2=edge S x) (hu : 0<u)
    (hs : frequency freq u<window S B x a b hx) :
    let lo := edge S x
    let hi := window S B x a b hx
    let Q := mixedExposureShearMeasure S x a b η hx hη hg
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (density R lo) (spectralDensity Q)
    let P := normalizedProfile S B x hx
    let s := frequency freq u
    let ρ := clampedPairAbsorption p M s
    let ρp := poleTraceDensity S M x a b hx ha.le hb.le s
    (2*(freq+u))*(-χ s*ρ/(2*Real.pi*Real.sqrt s)) = u^((3:ℝ)/2)*pairPart P χ M freq u ∧
    (2*(freq+u))*(-χ s*(ρ-ρp)/(2*Real.pi*Real.sqrt s)) =
      u^((5:ℝ)/2)*differencePart P χ M freq u := by
  intro lo hi Q R p P s ρ ρp
  have hpos : 0<delta freq u := mul_pos hu (by positivity)
  have hδ : s-lo=delta freq u := by unfold s lo; rw [← he,delta_ch]
  have hI : s ∈ Ioo lo hi := ⟨by linarith,hs⟩
  have hdom : delta freq u<4*gapAt S B x hx := by
    have H := hI.2.trans_le (original_window_below_other_poles S B x a b hx)
    unfold gapAt lo edge at *
    linarith
  have hExp := (actual_normalized_profile_on_physical_window S B M x a b η hM hx ha hb hη hg hw hd)
    (delta freq u) ⟨hpos,by linarith [hI.2]⟩
  have hFreq : lo+delta freq u=s := by linarith
  have hρ : ρ=literalPoleOpening lo M (delta freq u)*P (delta freq u) := by
    change clampedPairAbsorption p M (lo+delta freq u)=literalPoleOpening lo M (delta freq u)*P (delta freq u) at hExp
    rw [hFreq] at hExp
    exact hExp
  have hρp : ρp=literalPoleOpening lo M (delta freq u) := by
    have H := original_transmitted_pole_formula S B M x a b s hx ha hb hI
    change ρp=literalPoleOpening lo M (s-lo) at H
    rwa [hδ] at H
  have hsqrt : Real.sqrt s=freq+u := by
    unfold s frequency; rw [Real.sqrt_sq_eq_abs,abs_of_pos (add_pos hfreq hu)]
  have hC : ContDiffOn ℝ ∞ P (Iio (4*gapAt S B x hx)) :=
    contDiffOn_infty.2 (actual_normalized_profile_smooth S B x hx hw hd)
  have hD : P (delta freq u)-1=delta freq u*smoothSlope P (delta freq u) := by
    have h := actual_smooth_slope_exact P (4*gapAt S B x hx) (delta freq u)
      (by linarith [actual_gapAt_pos S B x hx hw hd]) hdom hC
    rw [show P 0=1 from actual_normalized_profile_at_zero S B x hx hw hd] at h
    exact h
  have hCommon : literalPoleOpening lo M (delta freq u) =
      M*(freq+u)/(96*Real.pi)*(u^((3:ℝ)/2)*(2*freq+u)^((3:ℝ)/2)) := by
    rw [literalPoleOpening,hFreq,hsqrt,delta_rpow freq u hfreq hu]
  have hDiff : ρ-ρp=literalPoleOpening lo M (delta freq u)*
    (delta freq u*smoothSlope P (delta freq u)) := by
    rw [hρ,hρp,← hD]
    ring
  have hh : 0<freq+u := add_pos hfreq hu
  have hp : u^((5:ℝ)/2)=u^((3:ℝ)/2)*u := by
    rw [show (5:ℝ)/2=3/2+1 by norm_num,Real.rpow_add hu,Real.rpow_one]
  constructor
  · rw [hsqrt,hρ,hCommon,pairPart]
    change 2*(freq+u)*(-χ (frequency freq u)*_ / _) = _
    field_simp [Real.pi_ne_zero,hh.ne']
  · rw [hsqrt,hDiff,hCommon,differencePart,hp,delta]
    change 2*(freq+u)*(-χ (frequency freq u)*_ / _) = _
    field_simp [Real.pi_ne_zero,hh.ne']

theorem original_time_amplitude_edge_normalization (P χ : ℝ → ℝ) (M freq : ℝ)
    (hfreq : 0<freq) (hχ : χ (freq^2)=1) (hP : P 0=1) :
    pairPart P χ M freq 0= -M/(192*Real.pi^2)*(2*freq)^((5:ℝ)/2) ∧
    differencePart P χ M freq 0= -M/(192*Real.pi^2)*(2*freq)^((7:ℝ)/2)*deriv P 0 := by
  have hp : 0<2*freq := by positivity
  have h5 : (2*freq)^((5:ℝ)/2)=(2*freq)^((3:ℝ)/2)*(2*freq) := by
    rw [show (5:ℝ)/2=3/2+1 by norm_num,Real.rpow_add hp,Real.rpow_one]
  have h7 : (2*freq)^((7:ℝ)/2)=(2*freq)^((3:ℝ)/2)*(2*freq)^2 := by
    rw [show (7:ℝ)/2=3/2+2 by norm_num,Real.rpow_add hp,Real.rpow_two]
  constructor
  · unfold pairPart delta frequency
    simp only [add_zero,zero_mul,hχ,hP,mul_one,h5]
    ring
  · unfold differencePart delta frequency
    simp only [add_zero,zero_mul,hχ,mul_one,h7,actual_smooth_slope_zero]
    ring

#print axioms original_frequency_change
#print axioms original_measured_time_amplitude_pointwise
#print axioms original_time_amplitude_edge_normalization
end
end SAQG.Full.Dynamics.MovingShearPhysicalWindowTime

/- Exact hoisted proof source: MovingShearTimeCutoff.lean; SHA256 0317a1687f699c8e8c9b0ff44faf4a615de219dbb9990a1942de7855da83f580 -/


/-! §30 (pw:time), same-window compact time amplitudes and equality
of their integrals with the original physical filtered clamped cuts. -/
namespace SAQG.Full.Dynamics.MovingShearTimeCutoff
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio SAQG.Full.Dynamics.Section16PoleOnset
open SAQG.Full.Dynamics.MovingShearGapChart SAQG.Full.Dynamics.MovingShearOpticalRegularity
open SAQG.Full.Dynamics.MovingShearFirstOptical SAQG.Full.Dynamics.MovingShearPhysicalWindowTime
open SAQG.Full.Dynamics.MovingShearSmoothDivision SAQG.Release.MeasuredFirstBranch
open SAQG.Release.FirstBandProfile
open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1400000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem freq_lt (freq u U : ℝ) (hfreq : 0<freq) (hu : 0≤u) (hlt : u<U) :
    frequency freq u<frequency freq U := by
  unfold frequency
  exact pow_lt_pow_left₀ (by linarith : freq+u<freq+U) (by linarith)
    (by norm_num : (2:ℕ)≠0)

private theorem freq_bound (freq u U : ℝ) (hfreq : 0<freq) (hu : 0≤u) (hlt : u≤U) :
    frequency freq u≤frequency freq U := by
  unfold frequency
  exact pow_le_pow_left₀ (by linarith) (by linarith : freq+u≤freq+U) 2

private theorem freq_delta (freq u : ℝ) : frequency freq u=freq^2+delta freq u := by
  unfold frequency delta; ring

theorem original_cutoff_amplitudes_compact_smooth (P χ : ℝ → ℝ) (M freq cap U₀ U : ℝ)
    (hfreq : 0<freq) (hcap : 0<cap) (hU₀ : 0<U₀) (hU : U₀<U) (hUpper : delta freq U<cap)
    (hP : ContDiffOn ℝ ∞ P (Iio cap)) (hχ : ContDiff ℝ ∞ χ)
    (hCut : ∀ s≥frequency freq U₀, χ s=0) :
    (∀ u≥U, pairPart P χ M freq u=0 ∧ differencePart P χ M freq u=0) ∧
    (∀ n : ℕ, ContDiffOn ℝ n (pairPart P χ M freq) (Ici 0) ∧
      ContDiffOn ℝ n (differencePart P χ M freq) (Ici 0)) := by
  have zeroχ (u : ℝ) (hu : U₀≤u) : χ (frequency freq u)=0 :=
    hCut _ (freq_bound freq U₀ u hfreq hU₀.le hu)
  refine ⟨fun u hu => by simp [pairPart,differencePart,zeroχ _ (hU.le.trans hu)], ?_⟩
  intro n
  have common (u : ℝ) (hu : u∈Ici (0:ℝ)) (h : u<U) :
      ContDiffAt ℝ n (fun z : ℝ =>
        (-M/(96*Real.pi^2))*χ (frequency freq z)*(freq+z)*(2*freq+z)^((3:ℝ)/2)) u ∧
      ContDiffAt ℝ n (fun z : ℝ => P (delta freq z)) u ∧
      ContDiffAt ℝ n (fun z : ℝ => smoothSlope P (delta freq z)) u := by
    have hf : ContDiff ℝ n (frequency freq) := by unfold frequency; fun_prop
    have hC : ContDiffAt ℝ n (fun z => χ (frequency freq z)) u :=
      ((contDiff_infty.1 hχ n).contDiffAt).comp u hf.contDiffAt
    have hD : ContDiff ℝ n (delta freq) := by unfold delta; fun_prop
    have hN : 0<2*freq+u := by linarith [show 0≤u from hu]
    have hA : ContDiffAt ℝ n (fun z : ℝ => (2*freq+z)^((3:ℝ)/2)) u :=
      (Real.contDiffAt_rpow_const_of_ne hN.ne').comp u (contDiffAt_const.add contDiffAt_id)
    have Hz := freq_lt freq u U hfreq hu h
    rw [freq_delta, freq_delta] at Hz
    have hu' : delta freq u<cap := (lt_of_add_lt_add_left Hz).trans hUpper
    refine ⟨((contDiffAt_const.mul hC).mul (contDiffAt_const.add contDiffAt_id)).mul hA,?_,?_⟩
    · exact (((contDiffOn_infty.1 hP n) _ hu').contDiffAt (Iio_mem_nhds hu')).comp u hD.contDiffAt
    · have hR : ContDiffAt ℝ n (smoothSlope P) (delta freq u) :=
        ((actual_smooth_slope_all_orders P cap hcap hP n) _ hu').contDiffAt (Iio_mem_nhds hu')
      exact hR.comp u hD.contDiffAt
  constructor
  · intro u hu
    by_cases h : u<U
    · obtain ⟨hC,hA,_⟩ := common u hu h
      exact (hC.mul hA).contDiffWithinAt
    · have hz : pairPart P χ M freq =ᶠ[𝓝 u] fun _=> (0:ℝ) := by
        filter_upwards [Ioi_mem_nhds (hU.trans_le (le_of_not_gt h))] with y hy
        simp [pairPart,zeroχ _ (show U₀<y from hy).le]
      exact ((contDiffAt_const : ContDiffAt ℝ n (fun _ : ℝ => (0:ℝ)) u).congr_of_eventuallyEq hz).contDiffWithinAt
  · intro u hu
    by_cases h : u<U
    · obtain ⟨hC,_,hA⟩ := common u hu h
      exact ((hC.mul (contDiffAt_const.add contDiffAt_id)).mul hA).contDiffWithinAt
    · have hz : differencePart P χ M freq =ᶠ[𝓝 u] fun _=> (0:ℝ) := by
        filter_upwards [Ioi_mem_nhds (hU.trans_le (le_of_not_gt h))] with y hy
        simp [differencePart,zeroχ _ (show U₀<y from hy).le]
      exact ((contDiffAt_const : ContDiffAt ℝ n (fun _ : ℝ => (0:ℝ)) u).congr_of_eventuallyEq hz).contDiffWithinAt

def spectralIntegrand (χ ρ : ℝ → ℝ) (T s : ℝ) : ℝ :=
  (-χ s*ρ s/(2*Real.pi*Real.sqrt s))*Real.sin (Real.sqrt s*T)

theorem original_compact_pair_and_difference_time_transforms
    (S : SpectralPort ι) (B : BaseFirstTwo S) (M x a b η freq U₀ U T : ℝ) (χ : ℝ → ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hη : 0<η)
    (hg : ∀ i, η≤S.mass i^2) (hw : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S))
    (hfreq : 0<freq) (he : freq^2=edge S x) (hU₀ : 0<U₀) (hU : U₀<U)
    (hBefore : frequency freq U<window S B x a b hx)
    (hχ : ContDiff ℝ ∞ χ) (hCut : ∀ s≥frequency freq U₀, χ s=0) :
    let lo := edge S x
    let hi := window S B x a b hx
    let Q := mixedExposureShearMeasure S x a b η hx hη hg
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (density R lo) (spectralDensity Q)
    let P := normalizedProfile S B x hx
    let ρ := clampedPairAbsorption p M
    let ρp := poleTraceDensity S M x a b hx ha.le hb.le
    let G := pairPart P χ M freq
    let H := differencePart P χ M freq
    (∀ u≥U, G u=0 ∧ H u=0) ∧
    (∀ n : ℕ, ContDiffOn ℝ n G (Ici 0) ∧ ContDiffOn ℝ n H (Ici 0)) ∧
      (∫ s in Ioo lo hi, spectralIntegrand χ ρ T s) =
        (∫ u in Ioi (0:ℝ), u^((3:ℝ)/2)*G u*Real.sin ((freq+u)*T)) ∧
      (∫ s in Ioo lo hi, spectralIntegrand χ (fun s => ρ s-ρp s) T s) =
        (∫ u in Ioi (0:ℝ), u^((5:ℝ)/2)*H u*Real.sin ((freq+u)*T)) := by
  intro lo hi Q R p P ρ ρp G H
  let sU := frequency freq U
  let s₀ := frequency freq U₀
  have hU1 : 0<U := hU₀.trans hU
  have hB : s₀<sU := freq_lt freq U₀ U hfreq hU₀.le hU
  have hGap := actual_gapAt_pos S B x hx hw hd
  have he' : freq^2=lo := he
  have hCp : delta freq U<4*gapAt S B x hx := by
    have H := hBefore.trans_le (original_window_below_other_poles S B x a b hx)
    rw [freq_delta,he] at H
    unfold edge gapAt at *
    linarith
  have hP : ContDiffOn ℝ ∞ P (Iio (4*gapAt S B x hx)) :=
    contDiffOn_infty.2 (actual_normalized_profile_smooth S B x hx hw hd)
  obtain ⟨hZero,hS⟩ := original_cutoff_amplitudes_compact_smooth P χ M freq
    (4*gapAt S B x hx) U₀ U hfreq (by linarith) hU₀ hU hCp hP hχ hCut
  have shrink (ρ₀ : ℝ → ℝ) : (∫ s in Ioo lo hi, spectralIntegrand χ ρ₀ T s) =
      ∫ s in Ioo lo sU, spectralIntegrand χ ρ₀ T s := by
    rw [← integral_indicator measurableSet_Ioo,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    refine .of_forall fun s => ?_
    by_cases hs : s∈Ioo lo hi
    · rw [Set.indicator_of_mem hs]
      by_cases hs' : s∈Ioo lo sU
      · rw [Set.indicator_of_mem hs']
      · rw [Set.indicator_of_notMem hs']
        have hz : sU≤s := le_of_not_gt (fun h => hs' ⟨hs.1,h⟩)
        simp [spectralIntegrand,hCut s (hB.le.trans hz)]
    · have hn : s∉Ioo lo sU := fun h => hs ⟨h.1,h.2.trans hBefore⟩
      rw [Set.indicator_of_notMem hs,Set.indicator_of_notMem hn]
  have extend (A : ℝ → ℝ) (d : ℝ) (hZ : ∀ u≥U, A u=0) :
      (∫ u in Ioo (0:ℝ) U, u^d*A u*Real.sin ((freq+u)*T)) =
        ∫ u in Ioi (0:ℝ), u^d*A u*Real.sin ((freq+u)*T) := by
    rw [← integral_indicator measurableSet_Ioo,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    refine .of_forall fun u => ?_
    by_cases hu : u∈Ioi (0:ℝ)
    · rw [Set.indicator_of_mem hu]
      by_cases hu' : u∈Ioo (0:ℝ) U
      · rw [Set.indicator_of_mem hu']
      · have hz : U≤u := le_of_not_gt (fun h => hu' ⟨hu,h⟩)
        rw [Set.indicator_of_notMem hu']
        simp [hZ u hz]
    · have hu' : u∉Ioo (0:ℝ) U := fun h => hu h.1
      rw [Set.indicator_of_notMem hu,Set.indicator_of_notMem hu']
  refine ⟨hZero,hS,?_,?_⟩
  · rw [shrink ρ,← extend G (3/2) (fun u hu => (hZero u hu).1),← he',
      original_frequency_change freq U hfreq hU1]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have H₁ := (original_measured_time_amplitude_pointwise S B M x a b η freq u χ
      hM hx ha hb hη hg hw hd hfreq he hu.1 ((freq_lt freq u U hfreq hu.1.le hu.2).trans hBefore)).1
    have hR : Real.sqrt (frequency freq u)=freq+u := by
      unfold frequency
      rw [Real.sqrt_sq_eq_abs,abs_of_pos (add_pos hfreq hu.1)]
    change 2*(freq+u)*spectralIntegrand χ ρ T (frequency freq u)=_
    rw [spectralIntegrand,← mul_assoc,H₁,hR]
  · rw [shrink (fun s => ρ s-ρp s),← extend H (5/2) (fun u hu => (hZero u hu).2),← he',
      original_frequency_change freq U hfreq hU1]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have H₁ := (original_measured_time_amplitude_pointwise S B M x a b η freq u χ
      hM hx ha hb hη hg hw hd hfreq he hu.1 ((freq_lt freq u U hfreq hu.1.le hu.2).trans hBefore)).2
    have hR : Real.sqrt (frequency freq u)=freq+u := by
      unfold frequency
      rw [Real.sqrt_sq_eq_abs,abs_of_pos (add_pos hfreq hu.1)]
    change 2*(freq+u)*spectralIntegrand χ (fun s => ρ s-ρp s) T (frequency freq u)=_
    rw [spectralIntegrand,← mul_assoc,H₁,hR]

#print axioms original_cutoff_amplitudes_compact_smooth
#print axioms original_compact_pair_and_difference_time_transforms
end
end SAQG.Full.Dynamics.MovingShearTimeCutoff

/- Exact hoisted proof source: MovingShearTimeLeadSlope.lean; SHA256 32ca53b8553522c6375b7119771108f89b07fbbabf530557e90408deb221ba3c -/


/-! The slope of the actual smooth optical extension is the precise
measured projector-curvature coefficient in Eq. (pw:time). -/
namespace SAQG.Full.Dynamics.MovingShearTimeLeadSlope
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio SAQG.Full.Dynamics.Section16PoleOnset
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Full.Dynamics.MovingShearGapChart
open SAQG.Full.Dynamics.MovingShearFirstOptical SAQG.Full.Dynamics.MovingShearEdgeOptical
open SAQG.Full.Dynamics.MovingShearOpticalRegularity SAQG.Full.Dynamics.MovingShearHarmonic
open SAQG.Release.MeasuredFirstBranch SAQG.Release.FirstBandProfile
open Filter Set MeasureTheory Asymptotics
open scoped Topology
noncomputable section
set_option maxHeartbeats 950000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_normalized_profile_actual_derivative (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b η : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hη : 0<η)
    (hg : ∀ i, η≤S.mass i^2) (hw : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) :
    let q := chartWeight S B x
    let q' := -2*q*higherReturn S x hx 0
    HasDerivAt (normalizedProfile S B x hx) (q'/(10*q^2)) 0 := by
  intro q q'
  let P := normalizedProfile S B x hx
  let cr := q'/(10*q^2)
  let lo := edge S x
  let hi := window S B x a b hx
  let W := mixedExposureShearMeasure S x a b η hx hη hg
  let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
  let p := (Ioo lo hi).piecewise (density R lo) (spectralDensity W)
  let A := fun d => clampedPairAbsorption p M (lo+d)/
    poleTraceDensity S M x a b hx ha.le hb.le (lo+d)
  have hE : (fun d => A d-(1+cr*d)) =O[𝓝[>] (0:ℝ)] (fun d => d^2) :=
    (original_moving_optical_edge_jet S B M x a b η hM hx ha hb hη hg hw hd).2.2
  obtain ⟨_,hA⟩ := original_physical_optical_ratio S B M x a b η hM hx ha hb hη hg hw hd
  have hWin : lo<hi := physical_first_window_nonempty S B x a b hx ha hb hw hd
  have hF : A =ᶠ[𝓝[>] (0:ℝ)] P := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hWin)] with d hD
    have H := hA (lo+d) (show lo+d∈Ioo lo hi from ⟨by linarith [hD.1],by linarith [hD.2]⟩)
    change A d = (3/4)*(∫ ξ in Ioo (0:ℝ) 1,
      SAQG.Release.Threshold.betaWeight ξ*centredRatio S B x hx ((lo+d-lo)*ξ/4)) at H
    rw [show lo+d-lo=d by ring] at H
    exact H
  have hE' : (fun d => P d-(1-(-cr)*d)) =O[𝓝[>] (0:ℝ)] (fun d => d^2) := by
    apply hE.congr' _ (.of_forall fun _ => rfl)
    filter_upwards [hF] with d he
    change A d-(1+cr*d)=P d-(1-(-cr)*d)
    rw [he]; ring
  have hLim := actual_edge_difference_slope_from_bigO P (-cr) hE'
  have hG : 0<4*gapAt S B x hx := mul_pos (by norm_num) (actual_gapAt_pos S B x hx hw hd)
  have hC := ((actual_normalized_profile_smooth S B x hx hw hd 1) 0 hG).contDiffAt (Iio_mem_nhds hG)
  have hD := (hC.differentiableAt (by norm_num)).hasDerivAt
  have hP₀ : P 0=1 := actual_normalized_profile_at_zero S B x hx hw hd
  have H : Tendsto (fun d : ℝ => (1-P d)/d) (𝓝[>] (0:ℝ)) (𝓝 (-(deriv P 0))) := by
    have H₁ := hD.tendsto_slope_zero_right.neg
    apply H₁.congr'
    apply Eventually.of_forall
    intro d
    change -(d⁻¹ • (P (0+d)-P 0))=(1-P d)/d
    rw [zero_add,hP₀,smul_eq_mul]
    ring
  have hq : deriv P 0=cr := neg_injective (tendsto_nhds_unique H hLim)
  change HasDerivAt P cr 0
  rw [← hq]
  exact hD

#print axioms original_normalized_profile_actual_derivative
end
end SAQG.Full.Dynamics.MovingShearTimeLeadSlope
