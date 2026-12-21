import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic

/-! §10.4. The actual complex Fourier–Laplace integral is analytic on
the entire strip of exponential integrability. It works for an
angular Hilbert-space value, not just a scalar representative. -/
open MeasureTheory Filter Set
open scoped FourierTransform Topology
namespace SAQG.Causal.Section10
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

def portFourierKernel (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((-Complex.I*(t:ℂ))*z)

def portFourierContinuation (g : ℝ → H) (z : ℂ) : H :=
  ∫ t : ℝ, portFourierKernel z t • g t

def genuineFourierStrip (b : ℝ) : Set ℂ := {z | |z.im| < b}

theorem genuine_fourier_strip_open (b : ℝ) : IsOpen (genuineFourierStrip b) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

theorem genuine_fourier_strip_convex (b : ℝ) : Convex ℝ (genuineFourierStrip b) := by
  have E : genuineFourierStrip b = (Complex.imCLM : ℂ → ℝ) ⁻¹' Ioo (-b) b := by
    ext z
    simp [genuineFourierStrip, abs_lt]
  rw [E]
  exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap

private theorem portFourierKernel_bound (z : ℂ) (t a : ℝ) (h : |z.im| ≤ a) :
    ‖portFourierKernel z t‖ ≤ Real.exp (a*|t|) := by
  rw [portFourierKernel, Complex.norm_exp, Real.exp_le_exp]
  have E : ((-Complex.I * (t:ℂ))*z).re = t*z.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [E]
  calc
    _ ≤ |t*z.im| := le_abs_self _
    _ = |t| * |z.im| := abs_mul _ _
    _ ≤ a*|t| := by
      rw [mul_comm a]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

omit [CompleteSpace H] in
private theorem portFourierKernel_deriv_meas (g : ℝ → H) (z : ℂ)
    (G : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun t : ℝ => ((-Complex.I*(t:ℂ))*portFourierKernel z t) • g t) volume :=
  (show Continuous (fun t : ℝ => (-Complex.I*(t:ℂ))*portFourierKernel z t) by
    unfold portFourierKernel
    fun_prop).aestronglyMeasurable.smul G

theorem original_exponential_integrability_gives_full_strip
    (g : ℝ → H) (G : AEStronglyMeasurable g volume)
    (M : ∀ b : ℝ, 0 < b → b < 1 → Integrable (fun t => Real.exp (b*|t|)*‖g t‖)) :
    AnalyticOnNhd ℂ (portFourierContinuation g) (genuineFourierStrip 1) := by
  apply DifferentiableOn.analyticOnNhd _ (genuine_fourier_strip_open 1)
  intro z hz
  have hz' : |z.im|<1 := hz
  let a : ℝ := (|z.im|+1)/2
  let b : ℝ := (a+1)/2
  have A : |z.im|<a := by dsimp [a]; linarith
  have B : a<b := by dsimp [b,a]; linarith
  have b1 : b<1 := by dsimp [b,a]; linarith
  have bp : 0<b := by linarith [abs_nonneg z.im]
  let c : ℝ := b-a
  have cp : 0<c := sub_pos.2 B
  let K (w : ℂ) (t : ℝ) := portFourierKernel w t • g t
  let K' (w : ℂ) (t : ℝ) := ((-Complex.I*(t:ℂ))*portFourierKernel w t) • g t
  have ok (w : ℂ) : AEStronglyMeasurable (K w) volume :=
    (show Continuous (fun t : ℝ => portFourierKernel w t) by
      unfold portFourierKernel; fun_prop).aestronglyMeasurable.smul G
  have integrableK : Integrable (K z) := by
    refine (M b bp b1).mono' (ok z) (Eventually.of_forall fun t => ?_)
    rw [show ‖K z t‖=‖portFourierKernel z t‖*‖g t‖ by exact norm_smul _ _]
    exact mul_le_mul_of_nonneg_right (portFourierKernel_bound z t b (A.trans B).le) (norm_nonneg _)
  have hD : ∀ᵐ t ∂(volume : Measure ℝ), ∀ w∈genuineFourierStrip a,
      HasDerivAt (fun x => K x t) (K' w t) w := by
    filter_upwards with t w _
    have h := (((hasDerivAt_id w).const_mul (-Complex.I*(t:ℂ))).cexp).smul_const (g t)
    simpa only [K,K',portFourierKernel,id_eq,mul_one,mul_comm] using h
  have hB : ∀ᵐ t ∂(volume : Measure ℝ), ∀ w∈genuineFourierStrip a,
      ‖K' w t‖ ≤ c⁻¹*(Real.exp (b*|t|)*‖g t‖) := by
    filter_upwards with t w hw
    have hw' : |w.im|<a := hw
    have hN : ‖-Complex.I*(t:ℂ)‖=|t| := by simp
    have hE : c*|t| ≤ Real.exp (c*|t|) := by linarith [Real.add_one_le_exp (c*|t|)]
    have hE' : |t| ≤ c⁻¹ * Real.exp (c*|t|) :=
      (le_inv_mul_iff₀ cp).2 (by simpa only [mul_comm] using hE)
    simp only [K',norm_smul,norm_mul,hN]
    calc
      _ ≤ ((c⁻¹ * Real.exp (c*|t|))*Real.exp (a*|t|))*‖g t‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hE' (portFourierKernel_bound w t a hw'.le)
          (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = _ := by
        rw [mul_assoc c⁻¹, ← Real.exp_add]
        have E : c*|t|+a*|t| = b*|t| := by dsimp [c]; ring
        rw [E,mul_assoc]
  have HD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    ((genuine_fourier_strip_open a).mem_nhds A) (Eventually.of_forall ok) integrableK
    (portFourierKernel_deriv_meas g z G) hB ((M b bp b1).const_mul c⁻¹) hD
  exact HD.2.differentiableAt.differentiableWithinAt

omit [CompleteSpace H] in
theorem original_strip_identity_from_real_window
    (f g : ℂ → H) (F : AnalyticOnNhd ℂ f (genuineFourierStrip 1))
    (G : AnalyticOnNhd ℂ g (genuineFourierStrip 1)) (a b : ℝ) (h : a < b)
    (E : ∀ x∈Ioo a b, f (x:ℂ)=g (x:ℂ)) :
    EqOn f g (genuineFourierStrip 1) := by
  let c : ℝ := (a+b)/2
  have C : c∈Ioo a b := ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩
  have T : Tendsto ((↑):ℝ→ℂ) (𝓝[≠] c) (𝓝[≠] (c:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun E => hx (Complex.ofReal_injective E)
  have V : ∀ᶠ x in 𝓝[≠] c, x∈Ioo a b := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds C.1 C.2)
  have W : ∀ᶠ x : ℝ in 𝓝[≠] c, f (x:ℂ)=g (x:ℂ) := V.mono E
  exact F.eqOn_of_preconnected_of_frequently_eq G (genuine_fourier_strip_convex 1).isPreconnected
    (show (c:ℂ)∈genuineFourierStrip 1 by simp [genuineFourierStrip]) (Tendsto.frequently_map _ T (fun _ hx => hx) W.frequently)

theorem original_oriented_radial_fourier_no_window
    (g : ℝ → H) (G : AEStronglyMeasurable g volume)
    (M : ∀ b : ℝ, 0 < b → b < 1 → Integrable (fun t => Real.exp (b*|t|)*‖g t‖))
    (a b : ℝ) (h : a < b) (E : ∀ x∈Ioo a b, portFourierContinuation g (x:ℂ)=0) :
    ∀ x : ℝ, portFourierContinuation g (x:ℂ)=0 := by
  have F := original_exponential_integrability_gives_full_strip g G M
  intro x
  exact original_strip_identity_from_real_window _ _ F analyticOnNhd_const a b h E
    (by simp [genuineFourierStrip])

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_exponential_integrability_gives_full_strip
#print axioms SAQG.Causal.Section10.original_strip_identity_from_real_window
#print axioms SAQG.Causal.Section10.original_oriented_radial_fourier_no_window
