import Release.Section33RetardedOscillator

/-! The clamped probability is not discretized: Bochner Fubini is
justified uniformly by its positive spectral gap and strict retarded
damping; every actual unequal-mass probability law can be used. -/
namespace SAQG.Release.Section33
open Set Filter MeasureTheory Complex
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

def positiveOscillatorMixture (P : Measure ℝ) (q t : ℝ) : ℂ :=
  ∫ y : ℝ, oscillator (Real.sqrt (q+y)) t ∂P

def physicalRetardedU (P : Measure ℝ) (q : ℝ) : ℝ→ℂ :=
  (Ioi 0).indicator (positiveOscillatorMixture P q)

def clampedRetardedResolvent (P : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ y : ℝ, ((y:ℂ)+z)⁻¹ ∂P

theorem original_clamped_retarded_time_support (P : Measure ℝ) (q : ℝ) {t : ℝ} (T : t≤0) :
    physicalRetardedU P q t=0 := by simp [physicalRetardedU,show ¬0<t by linarith]

private theorem damping_norm (σ : ℂ) (t : ℝ) :
    ‖timeDamping σ t‖=Real.exp (-σ.re*t) := by
  simp [timeDamping,Complex.norm_exp,Complex.mul_re]

private theorem sqrt_denom (q y : ℝ) (h : 0≤q+y) (σ : ℂ) :
    σ^2+(Real.sqrt (q+y):ℂ)^2=(y:ℂ)+((q:ℂ)+σ^2) := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt h,Complex.ofReal_add]
  ring

private theorem spectral_denom_ne_zero (q y : ℝ) (h : 0≤q+y)
    (σ : ℂ) (S : 0<σ.re) :
    (y:ℂ)+((q:ℂ)+σ^2)≠0 := by
  rw [← sqrt_denom q y h σ]
  let r := Real.sqrt (q+y)
  have E : σ^2+(r:ℂ)^2=(σ+(r:ℂ)*I)*(σ-(r:ℂ)*I) := by
    linear_combination ((r:ℂ)^2)*Complex.I_sq
  change σ^2+(r:ℂ)^2≠0
  rw [E]
  apply mul_ne_zero
  · intro Z
    have := congrArg Complex.re Z
    simp [Complex.mul_re] at this
    linarith
  · intro Z
    have := congrArg Complex.re Z
    simp [Complex.mul_re] at this
    linarith

theorem original_clamped_mixture_retarded_laplace
    (P : Measure ℝ) [IsFiniteMeasure P] (a q : ℝ) (A : 0<a) (Q : 0≤q)
    (gap : ∀ᵐ y ∂P, a≤y) (σ : ℂ) (S : 0<σ.re) :
    Integrable (fun t : ℝ=>timeDamping σ t*physicalRetardedU P q t) ∧
    Integrable (fun y : ℝ=>((y:ℂ)+((q:ℂ)+σ^2))⁻¹) P ∧
    (∫ t : ℝ,timeDamping σ t*physicalRetardedU P q t)=
      clampedRetardedResolvent P ((q:ℂ)+σ^2) := by
  let f : ℝ×ℝ→ℂ := fun p=>timeDamping σ p.2*oscillator (Real.sqrt (q+p.1)) p.2
  have F : Measurable f := by
    unfold f timeDamping oscillator
    fun_prop
  have E : Integrable (fun t : ℝ=>Real.exp (-σ.re*t)) positiveTime :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr S) 0
  have B : Integrable (fun p : ℝ×ℝ=>(Real.sqrt a)⁻¹*Real.exp (-σ.re*p.2))
      (P.prod positiveTime) :=
    (integrable_const _).mul_prod E
  have G : ∀ᵐ p ∂P.prod positiveTime, a≤p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_le continuous_const continuous_fst).measurableSet).2
    exact gap.mono (fun _ h=>Eventually.of_forall (fun _=>h))
  have INT : Integrable f (P.prod positiveTime) := by
    apply B.mono F.aestronglyMeasurable
    filter_upwards [G] with p h
    have K : Real.sqrt a≤Real.sqrt (q+p.1) := Real.sqrt_le_sqrt (by linarith)
    have AR : 0<Real.sqrt a := Real.sqrt_pos.2 A
    have BR : 0<Real.sqrt (q+p.1) := AR.trans_le K
    have D : (Real.sqrt (q+p.1))⁻¹≤(Real.sqrt a)⁻¹ := (inv_le_inv₀ BR AR).2 K
    unfold f
    rw [norm_mul,damping_norm,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ Real.exp (-σ.re*p.2)*(Real.sqrt (q+p.1))⁻¹ :=
        mul_le_mul_of_nonneg_left (oscillator_norm_bound BR _) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_comm ((Real.sqrt a)⁻¹)]
        exact mul_le_mul_of_nonneg_left D (Real.exp_pos _).le
  have readTime (t : ℝ) : (∫ y : ℝ,f (y,t) ∂P)=timeDamping σ t*positiveOscillatorMixture P q t := by
    change (∫ y : ℝ,timeDamping σ t*oscillator (Real.sqrt (q+y)) t ∂P)=_
    rw [integral_const_mul]
    rfl
  have readMass : (fun y : ℝ=>∫ t : ℝ,f (y,t) ∂positiveTime)=ᵐ[P]
      (fun y : ℝ=>((y:ℂ)+((q:ℂ)+σ^2))⁻¹) := by
    filter_upwards [gap] with y Y
    have h : 0<q+y := by linarith
    change (∫ t : ℝ,timeDamping σ t*oscillator (Real.sqrt (q+y)) t ∂positiveTime)=_
    rw [original_oscillator_retarded_laplace _ (Real.sqrt_pos.2 h) σ S,sqrt_denom q y h.le σ]
  have readLine : (fun t : ℝ=>timeDamping σ t*physicalRetardedU P q t)=
      (Ioi 0).indicator (fun t : ℝ=>timeDamping σ t*positiveOscillatorMixture P q t) := by
    funext t
    by_cases T : t∈Ioi (0:ℝ) <;> simp [physicalRetardedU,T]
  refine ⟨?_,INT.integral_prod_left.congr readMass,?_⟩
  · rw [readLine,integrable_indicator_iff measurableSet_Ioi]
    change Integrable (fun t : ℝ=>timeDamping σ t*positiveOscillatorMixture P q t) positiveTime
    simpa only [readTime] using INT.integral_prod_right
  · rw [readLine,integral_indicator measurableSet_Ioi]
    simp_rw [← readTime]
    rw [← integral_prod_symm f INT,integral_prod f INT,integral_congr_ae readMass]
    rfl

theorem original_clamped_resolvent_is_unmatched_fraction
    (P : Measure ℝ) [IsProbabilityMeasure P] (a q : ℝ) (A : 0<a) (Q : 0≤q)
    (gap : ∀ᵐ y ∂P, a≤y) (σ : ℂ) (S : 0<σ.re) :
    let z := (q:ℂ)+σ^2
    MetricContinuum.clampedResponse P z=1-z*clampedRetardedResolvent P z := by
  intro z
  obtain ⟨_,W,_⟩ := original_clamped_mixture_retarded_laplace P a q A Q gap σ S
  change Integrable (fun y : ℝ=>((y:ℂ)+z)⁻¹) P at W
  unfold MetricContinuum.clampedResponse clampedRetardedResolvent
  have read : (fun y : ℝ=>(y:ℂ)/((y:ℂ)+z))=ᵐ[P]
      (fun y : ℝ=>1-z*((y:ℂ)+z)⁻¹) := by
    filter_upwards [gap] with y Y
    have Z : (y:ℂ)+z≠0 := spectral_denom_ne_zero q y (by linarith) σ S
    field_simp [Z]
    ring
  rw [integral_congr_ae read,
    integral_sub (integrable_const _) (W.const_mul z),integral_const_mul]
  simp

#print axioms original_clamped_retarded_time_support
#print axioms original_clamped_mixture_retarded_laplace
#print axioms original_clamped_resolvent_is_unmatched_fraction
end
end SAQG.Release.Section33
