import Release.Section33RetardedClampedMixture
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Normed.Operator.Mul

/-! The retarded product in rev:drive is a three-fold *physical-time*
causal convolution. The ordinary Lebesgue convolutions are defined
before applying the probe frequency. Strict damping supplies all
integrability required by Fubini for the observed Laplace readout. -/
namespace SAQG.Release.Section33
open Set MeasureTheory Complex
open scoped Convolution
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

def physicalConvolve (f g : ℝ→ℂ) : ℝ→ℂ :=
  f ⋆[ContinuousLinearMap.mul ℂ ℂ,volume] g

def dampField (σ : ℂ) (f : ℝ→ℂ) : ℝ→ℂ :=
  fun t=>timeDamping σ t*f t

def retardedTidalKernel (P : Measure ℝ) (q : ℝ) : ℝ→ℂ :=
  fun t=>(-3:ℂ)*physicalConvolve (physicalConvolve (physicalRetardedU P q)
    (physicalRetardedU P q)) (physicalRetardedU P q) t

private theorem causal_convolve (f g : ℝ→ℂ) (F : ∀ t≤0,f t=0) (G : ∀ t≤0,g t=0)
    (t : ℝ) (T : t≤0) : physicalConvolve f g t=0 := by
  unfold physicalConvolve
  rw [convolution_def]
  apply integral_eq_zero_of_ae
  filter_upwards with u
  change f u*g (t-u)=0
  by_cases U : u≤0
  · rw [F u U,zero_mul]
  · rw [G (t-u) (by linarith),mul_zero]

theorem original_tidal_kernel_causal (P : Measure ℝ) (q t : ℝ) (T : t≤0) :
    retardedTidalKernel P q t=0 := by
  let f := physicalRetardedU P q
  have F (s : ℝ) (S : s≤0) : f s=0 := original_clamped_retarded_time_support P q S
  unfold retardedTidalKernel
  change (-3:ℂ)*physicalConvolve (physicalConvolve f f) f t=0
  rw [causal_convolve _ _ (causal_convolve f f F F) F t T,mul_zero]

private theorem damping_convolves (σ : ℂ) (f g : ℝ→ℂ) :
    dampField σ (physicalConvolve f g)=physicalConvolve (dampField σ f) (dampField σ g) := by
  funext t
  unfold dampField physicalConvolve
  rw [convolution_def,convolution_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  change timeDamping σ t*(f u*g (t-u))=
    (timeDamping σ u*f u)*(timeDamping σ (t-u)*g (t-u))
  have X : timeDamping σ t=timeDamping σ u*timeDamping σ (t-u) := by
    unfold timeDamping
    rw [← Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  rw [X]
  ring

private theorem convolution_read (f g : ℝ→ℂ) (F : Integrable f) (G : Integrable g) :
    Integrable (physicalConvolve f g) ∧
      (∫ x : ℝ,physicalConvolve f g x)=(∫ x : ℝ,f x)*(∫ x : ℝ,g x) := by
  unfold physicalConvolve
  exact ⟨F.integrable_convolution _ G,
    integral_convolution (ContinuousLinearMap.mul ℂ ℂ) F G⟩

theorem original_retarded_cubic_is_physical_causal_convolution
    (P : Measure ℝ) [IsFiniteMeasure P] (a q : ℝ) (A : 0<a) (Q : 0≤q)
    (gap : ∀ᵐ y ∂P, a≤y) (σ : ℂ) (S : 0<σ.re) :
    Integrable (dampField σ (retardedTidalKernel P q)) ∧
    (∫ t : ℝ,dampField σ (retardedTidalKernel P q) t)=
      -3*(clampedRetardedResolvent P ((q:ℂ)+σ^2))^3 := by
  obtain ⟨F,_,R⟩ := original_clamped_mixture_retarded_laplace P a q A Q gap σ S
  let f := physicalRetardedU P q
  change Integrable (dampField σ f) at F
  change (∫ t : ℝ,dampField σ f t)=clampedRetardedResolvent P ((q:ℂ)+σ^2) at R
  let h := dampField σ f
  obtain ⟨I₂,E₂⟩ := convolution_read h h F F
  obtain ⟨I₃,E₃⟩ := convolution_read (physicalConvolve h h) h I₂ F
  have C : dampField σ (retardedTidalKernel P q)=
      fun t=>(-3:ℂ)*physicalConvolve (physicalConvolve h h) h t := by
    have W (t : ℝ) : dampField σ (retardedTidalKernel P q) t=
        (-3:ℂ)*dampField σ (physicalConvolve (physicalConvolve f f) f) t := by
      change timeDamping σ t*((-3:ℂ)*physicalConvolve (physicalConvolve f f) f t)=_
      unfold dampField
      ring
    funext t
    rw [W,damping_convolves,damping_convolves]
  rw [C]
  refine ⟨I₃.const_mul _,?_⟩
  rw [integral_const_mul,E₃,E₂]
  change (-3:ℂ)*(((∫ t : ℝ,dampField σ f t)*(∫ t : ℝ,dampField σ f t))*
    (∫ t : ℝ,dampField σ f t))=_
  rw [R]
  ring

theorem original_retarded_physical_drive_exact
    (P : Measure ℝ) [IsProbabilityMeasure P] (a q : ℝ) (A : 0<a) (Q : 0≤q)
    (gap : ∀ᵐ y ∂P, a≤y) (ω ε : ℝ) (E : 0<ε) :
    let σ := (ε:ℂ)-I*(ω:ℂ)
    let z := (q:ℂ)-((ω:ℂ)+I*(ε:ℂ))^2
    1+z^3/3*(∫ t : ℝ,dampField σ (retardedTidalKernel P q) t)=
      1-(1-MetricContinuum.clampedResponse P z)^3 := by
  intro σ z
  have S : 0<σ.re := by simpa [σ,Complex.mul_re] using E
  have H := original_clamped_resolvent_is_unmatched_fraction P a q A Q gap σ S
  have R := (original_retarded_cubic_is_physical_causal_convolution P a q A Q gap σ S).2
  have Z : (q:ℂ)+σ^2=z := original_retarded_frequency_sign q ω ε
  dsimp only at H
  rw [Z] at H R
  rw [R,H]
  ring

#print axioms original_tidal_kernel_causal
#print axioms original_retarded_cubic_is_physical_causal_convolution
#print axioms original_retarded_physical_drive_exact
end
end SAQG.Release.Section33
