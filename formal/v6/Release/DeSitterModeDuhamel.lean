import Release.DeSitterJointGreen
import Release.ScalarRetardedOscillator

/-! Exact Duhamel identity in the scalar Fourier fibres of the common
de Sitter slab. The potential is the actual conformal KG coefficient
(massSq−2)a². A Wronskian computation identifies the causal time
convolution without postulating an integral equation for the fibre. -/
namespace SAQG.Release.ConformalScalarKG
open MeasureTheory Set ScalarRetardedOscillator
open scoped Interval
noncomputable section
set_option maxHeartbeats 1300000

theorem mode_duhamel (p : ℝ) (V u v : ℝ→ℝ) {t : ℝ} (ht : 0≤t)
    (hV : ContinuousOn V (Icc 0 t)) (hu0 : u 0=0) (hv0 : v 0=1)
    (hu : ∀ s∈Icc 0 t, HasDerivAt u (v s) s)
    (hv : ∀ s∈Icc 0 t, HasDerivAt v (-(p^2+V s)*u s) s) :
    u t = sine p t - ∫ s in 0..t, sine p (t-s)*V s*u s := by
  let K := fun s : ℝ => sine p (t-s)
  let K' := fun s : ℝ => -Real.cos (p*(t-s))
  have hK s : HasDerivAt K (K' s) s := by
    have H := (sine_differentiates p (t-s)).comp s ((hasDerivAt_id s).const_sub t)
    simpa only [K,K',Function.comp_def,id_eq,mul_neg,mul_one] using H
  have hK' s : HasDerivAt K' (-(p^2)*K s) s := by
    have he : deriv (sine p) = fun y => Real.cos (p*y) :=
      funext fun y => (sine_differentiates p y).deriv
    have H := ((sine_second_order p (t-s)).comp s ((hasDerivAt_id s).const_sub t)).neg
    rw [he] at H
    change HasDerivAt (fun u : ℝ => -Real.cos (p*(t-u))) _ s at H
    simpa only [K,K',id_eq,mul_neg,mul_one,neg_neg] using H
  let w := fun s => K' s*u s-K s*v s
  have hw s (hs : s∈Icc 0 t) : HasDerivAt w (K s*V s*u s) s := by
    have H := ((hK' s).mul (hu s hs)).sub ((hK s).mul (hv s hs))
    convert H using 1; ring
  have hkc : ContinuousOn K (Icc 0 t) := fun s hs => (hK s).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun s => K s*V s*u s) (Icc 0 t) :=
    (hkc.mul hV).mul (fun s hs => (hu s hs).continuousAt.continuousWithinAt)
  have hi : IntervalIntegrable (fun s => K s*V s*u s) volume 0 t :=
    (show ContinuousOn (fun s => K s*V s*u s) [[(0:ℝ),t]] by
      rwa [uIcc_of_le ht]).intervalIntegrable
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hw s (by rwa [uIcc_of_le ht] at hs)) hi
  have hwt : w t = -u t := by simp [w,K,K',sine]
  have hw0 : w 0 = -sine p t := by simp [w,K,hu0,hv0]
  rw [hwt,hw0] at H
  change ∫ s in 0..t, sine p (t-s)*V s*u s = -u t - -sine p t at H
  linarith

theorem deSitter_shared_mode_duhamel (p massSq T : ℝ)
    (hT₁ : T<1) (u v : ℝ→ℝ) (hu0 : u 0=0) (hv0 : v 0=1)
    (hu : ∀ t∈Icc 0 T, HasDerivAt u (v t) t)
    (hv : ∀ t∈Icc 0 T, HasDerivAt v (-(p^2+(massSq-2)*(deSitterScale t)^2)*u t) t)
    {t : ℝ} (ht : t∈Icc 0 T) :
    u t = sine p t -
      ∫ s in 0..t, sine p (t-s)*((massSq-2)*(deSitterScale s)^2)*u s := by
  apply mode_duhamel p (fun s => (massSq-2)*(deSitterScale s)^2) u v ht.1 _ hu0 hv0
    (fun s hs => hu s ⟨hs.1,hs.2.trans ht.2⟩)
    (fun s hs => hv s ⟨hs.1,hs.2.trans ht.2⟩)
  have hc : ContinuousOn deSitterScale (Icc 0 t) := fun s hs =>
    (scale_first ((hs.2.trans ht.2).trans_lt hT₁)).continuousAt.continuousWithinAt
  exact continuousOn_const.mul (hc.pow 2)

#print axioms mode_duhamel
#print axioms deSitter_shared_mode_duhamel
end
end SAQG.Release.ConformalScalarKG
