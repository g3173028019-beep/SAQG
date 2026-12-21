import Dynamics.MovingShearGapChart
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! §30.2: the apparently singular inverse-load quadrature is actually
a bounded logarithmic derivative of the same measured secular chart. -/
namespace SAQG.Full.Dynamics.MovingShearLoadReconstruction
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Full.Dynamics.MovingShearGapChart
open SAQG.Release.MeasuredFirstBranch SAQG.Release.FirstBandContactMeasure
open Set Filter MeasureTheory
open scoped Interval Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def amplitude (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0≤x) (h : ℝ) : ℝ :=
  h*centredRatio S B x hx h

def secantDen (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0≤x) (h : ℝ) : ℝ :=
  chartWeight S B x-h*higherReturn S x hx h

def regularIntegrand (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0≤x) (h : ℝ) : ℝ :=
  (higherReturn S x hx h+h*higherReturnSlope S x hx h)/secantDen S B x hx h

private theorem den_pos_in_window (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < lowest S (x+min a b)-lowest S x)
    (ht₂ : t < gapAt S B x hx) :
    0 < secantDen S B x hx t := by
  rcases ht₀.eq_or_lt with he|hp
  · rw [← he,secantDen,zero_mul,sub_zero]
    exact actual_first_projector_pos S B x hx hw hd
  have hR := (original_window_ratio_centre S B x a b hx ha hb hw hd t ⟨hp,ht₁⟩ ht₂).2.2.1
  have hD : 0<chartWeight S B x+t^2*higherReturnSlope S x hx t :=
    add_pos_of_pos_of_nonneg (actual_first_projector_pos S B x hx hw hd)
      (mul_nonneg (sq_nonneg _) (original_return_positive S B x hx hw hd ht₂).2)
  rw [centredRatio] at hR
  unfold secantDen
  exact (div_pos_iff_of_pos_right hD).1 hR

theorem actual_reconstruction_regular_integrand (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) (lowest S (x+min a b)-lowest S x)) (hg : t < gapAt S B x hx) :
    (amplitude S B x hx t)⁻¹-t⁻¹ = regularIntegrand S B x hx t := by
  have hD := den_pos_in_window S B x a b hx ha hb hw hd ht.1.le ht.2 hg
  have hN : 0<chartWeight S B x+t^2*higherReturnSlope S x hx t :=
    add_pos_of_pos_of_nonneg (actual_first_projector_pos S B x hx hw hd)
      (mul_nonneg (sq_nonneg _) (original_return_positive S B x hx hw hd hg).2)
  unfold amplitude centredRatio regularIntegrand secantDen at *
  field_simp [ht.1.ne',hD.ne',hN.ne']
  ring

theorem original_load_reconstruction_exponential (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (lowest S (x+min a b)-lowest S x)) (hg : h < gapAt S B x hx) :
    ContinuousAt (regularIntegrand S B x hx) 0 ∧
    inverseGap (lowest S) x a b h = h/chartWeight S B x *
      Real.exp (∫ t in Ioo (0:ℝ) h, (amplitude S B x hx t)⁻¹-t⁻¹) := by
  let D := secantDen S B x hx
  let q := chartWeight S B x
  let I := regularIntegrand S B x hx
  have hq : 0<q := actual_first_projector_pos S B x hx hw hd
  have hdp (t : ℝ) (ht : t∈Icc 0 h) : 0<D t :=
    den_pos_in_window S B x a b hx ha hb hw hd ht.1 (ht.2.trans_lt hh.2) (ht.2.trans_lt hg)
  have hD0 : D 0=q := by unfold D secantDen q; simp
  have hDiffer (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt D (-(higherReturn S x hx t+t*higherReturnSlope S x hx t)) t := by
    have H := ((hasDerivAt_id t).mul (actual_return_derivative S B x hx (ht.2.trans_lt hg))).const_sub q
    convert H using 1
    · rfl
    · simp [id_eq,Pi.mul_apply,add_comm]
  have hCont (t : ℝ) (ht : t∈Icc 0 h) : ContinuousAt I t := by
    have hR := (actual_return_derivative S B x hx (ht.2.trans_lt hg)).continuousAt
    have hR' := (slope_cont_at S B x hx (ht.2.trans_lt hg)).continuousAt
    have hI : ContinuousAt (fun y : ℝ => y) t := continuousAt_id
    exact (hR.add (hI.mul hR')).div (hDiffer t ht).continuousAt (hdp t ht).ne'
  have hLog (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivAt (fun y => -Real.log (D y)) (I t) t := by
    have H := (Real.hasDerivAt_log (hdp t ht).ne').comp t (hDiffer t ht)
    convert H.neg using 1
    · rfl
    · unfold I regularIntegrand D
      ring
  have hIntegral : (∫ t in Ioo (0:ℝ) h, (amplitude S B x hx t)⁻¹-t⁻¹) =
      Real.log q-Real.log (D h) := by
    have hC : ContinuousOn I (Icc 0 h) := fun t ht => (hCont t ht).continuousWithinAt
    calc
      _ = ∫ t in Ioo (0:ℝ) h, I t := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        exact actual_reconstruction_regular_integrand S B x a b hx ha hb hw hd
          ⟨ht.1,ht.2.trans hh.2⟩ (ht.2.trans hg)
      _ = ∫ t in (0:ℝ)..h, I t := by rw [intervalIntegral.integral_of_le hh.1.le,integral_Ioc_eq_integral_Ioo]
      _ = _ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hLog t (by
          simpa only [uIcc_of_le hh.1.le] using ht)) (hC.intervalIntegrable_of_Icc hh.1.le),hD0]
        ring
  refine ⟨hCont 0 ⟨le_rfl,hh.1.le⟩,?_⟩
  have hInv := (original_window_ratio_centre S B x a b hx ha hb hw hd h hh hg).2.1
  change inverseGap (lowest S) x a b h = h/D h at hInv
  have hpos := hdp h ⟨hh.1.le,le_rfl⟩
  rw [hIntegral,Real.exp_sub,Real.exp_log hq,Real.exp_log hpos,hInv]
  change h/D h = (h/q)*(q/D h)
  field_simp [hq.ne',hpos.ne']

#print axioms actual_reconstruction_regular_integrand
#print axioms original_load_reconstruction_exponential
end
end SAQG.Full.Dynamics.MovingShearLoadReconstruction
