import Release.MeasuredRealBoundary
import Mathlib.Tactic

/-! Exact tail of the candidate high released density, computed from
the true clamped complex boundary. Its measure identification is separate. -/
namespace SAQG.Release.ReleasedDensityTail
open Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredRealBoundary
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem physical_released_density_tail (S : SpectralPort ι)
    (M x a b δ m : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hm : 0 < m) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    let K := fullLip Q (actualSamples S x a b) U M
    Tendsto (fun s => (Real.log (s/m))^2 *
      (highClampedAbsorption S M x a b s/(2*Real.pi*Complex.normSq (K s))))
      atTop (𝓝 (16*Real.pi^2/(M*a*b))) := by
  intro Q U K
  let C := M*a*b/(16*Real.pi^2)
  have hU : 0 < U := by
    have hs : 0 ≤ ∑ i, S.mass i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold U MixedKernelLog.ceilingMass
    linarith
  have hRe : Tendsto (fun s => (K s).re/Real.log (s/m)) atTop (𝓝 C) :=
    physical_real_lip_log_coefficient S M x a b δ m hM.le hx ha.le hb.le hd hg hm
  have hAbs := actual_weighted_clamped_absorption_limit S M x a b hx ha.le hb.le
  have hIm : Tendsto (fun s => (K s).im) atTop (𝓝 (-(M*a*b/(8*Real.pi))/2)) := by
    apply (hAbs.neg.div_const 2).congr'
    filter_upwards [eventually_gt_atTop (16*U)] with s hs
    have hs' : 0 < s := by linarith
    unfold K
    rw [fullLip_imaginary_exact Q (actualSamples S x a b) U M s hs'.ne']
    unfold highClampedAbsorption
    change _ = -(Real.pi*(M/(32*Real.pi^2))*highWeight U (actualSamples S x a b) s)
    ring
  have hLog : Tendsto (fun s => Real.log (s/m)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hm)
  have hIm0 := hIm.div_atTop hLog
  have hD : Tendsto (fun s => 2*Real.pi*(((K s).re/Real.log (s/m))^2+
      ((K s).im/Real.log (s/m))^2)) atTop (𝓝 (2*Real.pi*C^2)) := by
    simpa using ((hRe.pow 2).add (hIm0.pow 2)).const_mul (2*Real.pi)
  have hc : 0 < C := by unfold C; positivity
  have hp : 2*Real.pi*C^2 ≠ 0 := by positivity
  have hQuot := hAbs.div hD hp
  have hCoeff : M*a*b/(8*Real.pi)/(2*Real.pi*C^2) = 16*Real.pi^2/(M*a*b) := by
    unfold C
    field_simp [Real.pi_ne_zero,hM.ne',ha.ne',hb.ne']
    norm_num
  rw [hCoeff] at hQuot
  apply hQuot.congr
  intro s
  let L := Real.log (s/m)
  change highClampedAbsorption S M x a b s /
      (2*Real.pi*(((K s).re/L)^2+((K s).im/L)^2)) =
    L^2*(highClampedAbsorption S M x a b s/(2*Real.pi*Complex.normSq (K s)))
  have hNs : (K s).re^2+(K s).im^2 = Complex.normSq (K s) := by
    simp [Complex.normSq_apply,pow_two]
  rw [div_pow,div_pow,← add_div,hNs,← mul_div_assoc,div_div_eq_mul_div]
  ring

#print axioms physical_released_density_tail
end
end SAQG.Release.ReleasedDensityTail
