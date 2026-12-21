import Dynamics.OrderActualJump
import Dynamics.OrderGaussianSubordination
import Dynamics.RingSqrtScalar
import Quantum.ResponseCalculus

/-! Exact total time T and fraction u for both physical branches.
Feynmanization before momentum integration removes the need to
assert a nonlinear product-to-simplex change of variables. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

def properTimeTwoLeg (d T : ℝ) : ℝ≥0∞ := ENNReal.ofReal (T*Real.exp (-T*d))

theorem properTimeTwoLeg_integral (d : ℝ) (hd : 0 < d) :
    (∫⁻ t, properTimeTwoLeg d t ∂ringTime)=ENNReal.ofReal ((d^2)⁻¹) := by
  have hI : Integrable (fun t => t*Real.exp (-(d*t))) ringTime := by
    have h := scaledGamma_integrable 2 d (by norm_num) hd
    simpa only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one] using h
  have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=d) (by norm_num) hd
  have h₂ : Real.Gamma (2:ℝ) = 1 := by
    simpa only [one_add_one_eq_two,Real.Gamma_one,mul_one] using (Real.Gamma_add_one (s:=1) one_ne_zero)
  have hR : (∫ t, t*Real.exp (-(d*t)) ∂ringTime)= (d^2)⁻¹ := by
    simpa only [ringTime,show (2:ℝ)-1=1 by norm_num,Real.rpow_one,h₂,mul_one,
      Real.rpow_two,one_div d,inv_pow] using hG
  unfold properTimeTwoLeg
  simp_rw [show ∀ t : ℝ, -t*d=-(d*t) from fun t => by ring]
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (ringTime_ae.mono (fun _ ht => mul_nonneg ht.le (Real.exp_pos _).le)),hR]

def reciprocalMeasuredPort (S : SpectralPort ι) (l : ℝ) : ℝ :=
  (portResponse S.dynamics l)⁻¹

theorem reciprocalMeasuredPort_pos (S : SpectralPort ι) (l : ℝ) (hl : 0 ≤ l) :
    0 < reciprocalMeasuredPort S l := by
  unfold reciprocalMeasuredPort
  rw [S.dynamics_T,← S.moment_one l hl]
  exact inv_pos.2 (S.moment_pos 1 l hl)

def actualTwoLegExpectation (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (t u : ℝ) (f : ℝ×ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q, f q ∂((measuredTimeLaw S hr hs t).prod (measuredTimeLaw S hr hs u))

theorem actualTwoLegExpectation_measurable {E : Type*} [MeasurableSpace E]
    (S : SpectralPort ι) (hR : (schurGuideR S).PosDef) (hs : baseVisibleSpread S)
    (t u : E → ℝ) (f : E × (ℝ×ℝ) → ℝ≥0∞) (ht : Measurable t) (hu : Measurable u)
    (hf : Measurable f) :
    Measurable (fun e => actualTwoLegExpectation S hR hs (t e) (u e) (fun q => f (e,q))) := by
  let Q := measuredJumpRates S hR hs
  let g := fun q : (E × ℝ) × ℝ => f (q.1.1,(q.1.2,q.2))
  have hg : Measurable g :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hU : Measurable (fun x : E × ℝ => u x.1) := hu.comp measurable_fst
  have hru : Measurable (fun x : E×ℝ => Real.toNNReal (u x.1*Q.total)) :=
    measurable_real_toNNReal.comp (hU.mul_const Q.total)
  have hrt : Measurable (fun x : E => Real.toNNReal (t x*Q.total)) :=
    measurable_real_toNNReal.comp (ht.mul_const Q.total)
  have hInner := driftCompoundTimeLaw_lintegral_measurable Q.jumpMix _ _ g hru hU hg
  convert driftCompoundTimeLaw_lintegral_measurable Q.jumpMix _ _
    (fun x : E × ℝ => ∫⁻ y, g (x,y) ∂Q.timeLaw (u x.1)) hrt ht hInner using 1
  funext e
  unfold actualTwoLegExpectation
  have hm : Measurable (fun q : ℝ×ℝ => f (e,q)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod (fun q : ℝ×ℝ => f (e,q)) hm.aemeasurable

theorem actualTwoLegExpectation_factor (S : SpectralPort ι) (hR : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (t u A B : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    actualTwoLegExpectation S hR hs t u (fun q => laplaceFactor A q.1*laplaceFactor B q.2) =
      ENNReal.ofReal (Real.exp (-t*(reciprocalMeasuredPort S A-reciprocalMeasuredPort S 0)-
        u*(reciprocalMeasuredPort S B-reciprocalMeasuredPort S 0))) := by
  have hM (a : ℝ) : Measurable (laplaceFactor a) := by unfold laplaceFactor; fun_prop
  unfold actualTwoLegExpectation
  calc
    _ = (∫⁻ x, laplaceFactor A x ∂measuredTimeLaw S hR hs t)*
        (∫⁻ y, laplaceFactor B y ∂measuredTimeLaw S hR hs u) :=
      lintegral_prod_mul (hM A).aemeasurable (hM B).aemeasurable
    _ = _ := by
      rw [measuredTimeLaw_laplace S hR hs t A ht hA,measuredTimeLaw_laplace S hR hs u B hu hB,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      unfold reciprocalMeasuredPort
      congr 2
      ring

def measuredTimeWeight (S : SpectralPort ι) (c T : ℝ) : ℝ≥0∞ :=
  properTimeTwoLeg (reciprocalMeasuredPort S 0+c) T

/-- The common proper-time density factor at any original two
spectral arguments, with analytic c fixed through both legs. -/
theorem measuredTimeWeight_pair (S : SpectralPort ι) (hR : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c T u A B : ℝ) (hT : 0 ≤ T) (hu : u ∈ Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    properTimeTwoLeg (mix u (reciprocalMeasuredPort S A+c) (reciprocalMeasuredPort S B+c)) T =
      measuredTimeWeight S c T * actualTwoLegExpectation S hR hs (T*(1-u)) (T*u)
        (fun q => laplaceFactor A q.1*laplaceFactor B q.2) := by
  rw [actualTwoLegExpectation_factor S hR hs _ _ A B
    (mul_nonneg hT (sub_nonneg.2 hu.2)) (mul_nonneg hT hu.1) hA hB]
  unfold measuredTimeWeight properTimeTwoLeg
  rw [← ENNReal.ofReal_mul (mul_nonneg hT (Real.exp_nonneg _)),mul_assoc,← Real.exp_add]
  congr 2
  unfold mix
  ring

#print axioms properTimeTwoLeg_integral
#print axioms actualTwoLegExpectation_measurable
#print axioms measuredTimeWeight_pair
end SAQG.Full.Dynamics
