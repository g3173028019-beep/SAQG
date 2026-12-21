import Causal.MovingCut
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! §12.4, wedge:kernel. Actual Abel-regularized momentum Gaussian, not an
ordinary absolutely integrable kernel at zero damping. -/
namespace SAQG.Causal
open MeasureTheory Complex Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 700000

def dampCoefficient (ħ τ ε : ℝ) : ℂ :=
  (ε : ℂ) + ((τ/(2*ħ) : ℝ) : ℂ)*I

def momentumAbel (ħ τ ε q : ℝ) : ℂ :=
  (∫ p : ℝ, exp (I*((q/ħ : ℝ) : ℂ)*p) * exp (-dampCoefficient ħ τ ε*(p:ℂ)^2)) /
    ((2*Real.pi*ħ : ℝ) : ℂ)

def gaussianValue (r b : ℂ) : ℂ :=
  ((Real.pi:ℂ)/b)^(1/2:ℂ) * exp (-r^2/(4*b))

def closedAbel (ħ τ ε q : ℝ) : ℂ :=
  gaussianValue ((q/ħ:ℝ):ℂ) (dampCoefficient ħ τ ε) / ((2*Real.pi*ħ : ℝ) : ℂ)

theorem gaussian_abel_evaluation (ħ τ ε q : ℝ) (he₀ : 0<ε) :
    momentumAbel ħ τ ε q = closedAbel ħ τ ε q := by
  have hb : 0 < (dampCoefficient ħ τ ε).re := by simpa only [dampCoefficient, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] using he₀
  unfold momentumAbel closedAbel gaussianValue
  rw [fourierIntegral_gaussian hb]

private theorem gaussianValue_cont (r b : ℂ) (hb : b ≠ 0)
    (hs : (Real.pi:ℂ)/b ∈ Complex.slitPlane) :
    ContinuousAt (gaussianValue r) b := by
  have hπ : ContinuousAt (fun z : ℂ => (Real.pi:ℂ)/z) b := continuousAt_const.div continuousAt_id hb
  have H : ContinuousAt (fun z : ℂ => z^(1/2:ℂ)) ((Real.pi:ℂ)/b) :=
    continuousAt_cpow_const hs
  have h₁ := ContinuousAt.comp' (f := fun z : ℂ => (Real.pi:ℂ)/z) H hπ
  let D := fun z : ℂ => (4:ℂ)*z
  let E := fun z : ℂ => -r^2 / D z
  have hd : ContinuousAt D b := continuousAt_const.mul continuousAt_id
  have hE : ContinuousAt E b := continuousAt_const.div hd (mul_ne_zero (by norm_num) hb)
  have h₂ : ContinuousAt (fun z => exp (E z)) b :=
    ContinuousAt.comp' (f := E) continuous_exp.continuousAt hE
  unfold gaussianValue
  exact h₁.mul h₂

private theorem div_nonreal (b : ℂ) (hi : b.im ≠ 0) : (Real.pi:ℂ)/b ∈ Complex.slitPlane := by
  have h0 : b ≠ 0 := fun h => hi (by rw [h,zero_im])
  right
  rw [Complex.div_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, zero_div, zero_sub]
  exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero hi)
    ((Complex.normSq_pos.mpr h0).ne'))

private theorem damp_im_at_zero (ħ τ : ℝ) (hh : 0<ħ) (ht : 0<τ) :
    (dampCoefficient ħ τ 0).im ≠ 0 := by
  have t : 0 < τ/(2*ħ) := by positivity
  simpa only [dampCoefficient, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] using t.ne'

theorem closedAbel_cont (ħ τ q : ℝ) (hh : 0<ħ) (ht : 0<τ) :
    ContinuousAt (fun ε => closedAbel ħ τ ε q) 0 := by
  let z := dampCoefficient ħ τ
  have zc : ContinuousAt z 0 := Complex.continuous_ofReal.continuousAt.add continuousAt_const
  have hi := damp_im_at_zero ħ τ hh ht
  have h0 : z 0 ≠ 0 := fun e => hi (by rw [show dampCoefficient ħ τ 0 = 0 from e,zero_im])
  have cg := gaussianValue_cont ((q/ħ:ℝ):ℂ) (z 0) h0 (div_nonreal _ hi)
  have cc : ContinuousAt (fun ε => gaussianValue ((q/ħ:ℝ):ℂ) (z ε)) 0 :=
    ContinuousAt.comp' (f := z) cg zc
  unfold closedAbel
  exact ContinuousAt.div_const cc ((2*Real.pi*ħ : ℝ) : ℂ)

theorem causal_abel_limit (ħ τ q : ℝ) (hh : 0<ħ) (ht : 0<τ) :
    Tendsto (fun ε => momentumAbel ħ τ ε q) (𝓝[>] (0:ℝ)) (𝓝 (closedAbel ħ τ 0 q)) := by
  have h : Tendsto (fun ε => closedAbel ħ τ ε q) (𝓝[>] (0:ℝ)) (𝓝 (closedAbel ħ τ 0 q)) :=
    (closedAbel_cont ħ τ q hh ht).tendsto.mono_left nhdsWithin_le_nhds
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (gaussian_abel_evaluation ħ τ ε q hε).symm

theorem abel_exponent_at_zero (ħ τ q : ℝ) (hh : 0<ħ) (ht : 0<τ) :
    -((q/ħ:ℝ):ℂ)^2/(4*dampCoefficient ħ τ 0) = I*(q:ℂ)^2/(2*(ħ:ℂ)*(τ:ℂ)) := by
  simp [dampCoefficient]
  have hh' : (ħ:ℂ) ≠ 0 := by exact ofReal_ne_zero.mpr hh.ne'
  have ht' : (τ:ℂ) ≠ 0 := by exact ofReal_ne_zero.mpr ht.ne'
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- The principal branch forced by positive damping on a positive interval.
Written in the manuscript's `1/(2πiℏτ)^{1/2}` normalization. -/
theorem abel_kernel_manuscript (ħ τ q : ℝ) (hh : 0<ħ) (ht : 0<τ) :
    closedAbel ħ τ 0 q =
      exp (I*(q:ℂ)^2/(2*(ħ:ℂ)*(τ:ℂ))) /
      ((↑(2*Real.pi*ħ*τ : ℝ)*I)^(1/2:ℂ)) := by
  let c : ℝ := 2*Real.pi*ħ
  let A : ℂ := (↑(2*Real.pi*ħ*τ : ℝ)*I)
  have hc : 0<c := by unfold c; positivity
  have hi : A.im ≠ 0 := by
    unfold A; rw [mul_I_im,ofReal_re]
    positivity
  have hn : A ≠ 0 := fun h => hi (by rw [h, zero_im])
  have harg : A.arg ≠ Real.pi := fun h => hi ((arg_eq_pi_iff.mp h).2)
  have hhalf : ((↑(c^2 : ℝ):ℂ)^(1/2:ℂ)) = (c:ℂ) := by
    have e : (c^2)^(1/2:ℝ)=c := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hc.le]
    have h := Complex.ofReal_cpow (sq_nonneg c) (1/2:ℝ)
    rw [e] at h
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using h.symm
  have hpi : (Real.pi:ℂ)/dampCoefficient ħ τ 0 = (↑(c^2:ℝ):ℂ)*A⁻¹ := by
    unfold c A dampCoefficient
    simp only [ofReal_zero, zero_add]
    push_cast
    have hπ : (↑Real.pi:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hħ : (ħ:ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
    have hτ : (τ:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    field_simp
  unfold closedAbel gaussianValue
  rw [abel_exponent_at_zero ħ τ q hh ht, hpi, ofReal_mul_cpow (sq_nonneg c),
    hhalf, inv_cpow A _ harg]
  let E := exp (I*(q:ℂ)^2/(2*(ħ:ℂ)*(τ:ℂ)))
  change (c:ℂ)*(A^(1/2:ℂ))⁻¹*E/(c:ℂ) = E/(A^(1/2:ℂ))
  have hcn : (c:ℂ)≠0 := ofReal_ne_zero.mpr hc.ne'
  have e : (c:ℂ)*(A^(1/2:ℂ))⁻¹*E*(c:ℂ)⁻¹ =
      E*(A^(1/2:ℂ))⁻¹*((c:ℂ)*(c:ℂ)⁻¹) := by ring
  simp only [div_eq_mul_inv, one_mul] at e ⊢
  rw [e, mul_inv_cancel₀ hcn, mul_one]

theorem kernel_limit_exact (ħ τ q : ℝ) (hh : 0<ħ) (ht : 0<τ) :
    Tendsto (fun ε => momentumAbel ħ τ ε q) (𝓝[>] (0:ℝ))
      (𝓝 (exp (I*(q:ℂ)^2/(2*(ħ:ℂ)*(τ:ℂ))) /
      ((↑(2*Real.pi*ħ*τ : ℝ)*I)^(1/2:ℂ)))) := by
  rw [← abel_kernel_manuscript ħ τ q hh ht]
  exact causal_abel_limit ħ τ q hh ht

#print axioms gaussian_abel_evaluation
#print axioms causal_abel_limit
#print axioms abel_exponent_at_zero
#print axioms kernel_limit_exact
end
end SAQG.Causal
