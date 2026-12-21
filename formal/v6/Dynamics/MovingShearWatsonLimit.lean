import Dynamics.MovingShearWatsonPhase
import Dynamics.MovingShearWatsonMoments
import Dynamics.MovingShearWatsonTail

/-! Leading model, exact phase and half-order remainder, before
inserting a specific first-window density. -/
noncomputable section
open MeasureTheory Set Filter Topology Asymptotics
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace SAQG.Full.Dynamics.Section30.Watson

def dampedModel (n : ℕ) (x : ℝ) : ℂ :=
  ((x^((n:ℝ)-1/2):ℝ):ℂ)*Complex.exp (-(x:ℂ))

def printedPhase (n : ℕ) : ℂ :=
  Complex.exp (((n:ℂ)*((Real.pi:ℂ)/2)+(Real.pi:ℂ)/4)*Complex.I)

def momentScale (n : ℕ) : ℂ :=
  (∏ j ∈ Finset.range n, ((j:ℂ)+1/2))

theorem oscillatory_damped_exact (n : ℕ) (T : ℝ) :
    oscillatoryHalfline T 0 (dampedModel n) =
      momentScale n*((modelFrequency T)⁻¹^n*((Real.pi:ℂ)/modelFrequency T)^(1/2:ℂ)) := by
  have h : 0<(modelFrequency T).re := by simp [modelFrequency,Complex.mul_re]
  unfold oscillatoryHalfline
  trans ∫ x in Ioi (0:ℝ), dampedPower (modelFrequency T) ((n:ℝ)-1/2) x
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    unfold dampedModel phase carrier dampedPower modelFrequency
    dsimp only
    rw [mul_assoc,← Complex.exp_add]
    congr 2
    ring
  · rw [damped_general_half_moment _ h n,momentScale,mul_assoc]

theorem model_normalized_difference (n : ℕ) :
    (fun T : ℝ => normalizedModel n ((T⁻¹:ℝ):ℂ)-normalizedModel n 0)
      =O[atTop] (fun T : ℝ => T⁻¹) := by
  have ht : Tendsto (fun T : ℝ => ((T⁻¹:ℝ):ℂ)) atTop (𝓝 (0:ℂ)) := by
    change Tendsto (Complex.ofReal ∘ fun r : ℝ => r⁻¹) atTop (𝓝 (Complex.ofReal 0))
    exact (Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.comp
      (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 (0:ℝ)))
  obtain ⟨C,hC⟩ := ((normalized_model_isBigO_sub n).comp_tendsto ht).bound
  refine IsBigO.of_bound C (hC.mono fun T hT => ?_)
  simpa [Function.comp_apply] using hT

theorem damped_phase_asymptotic (n : ℕ) :
    (fun T : ℝ => oscillatoryHalfline T 0 (dampedModel n) -
      momentScale n*(Real.sqrt Real.pi:ℂ)*printedPhase n*((T^(-(n:ℝ)-1/2):ℝ):ℂ))
      =O[atTop] (fun T : ℝ => T^(-(n:ℝ)-3/2)) := by
  obtain ⟨C,hC⟩ := (model_normalized_difference n).bound
  refine IsBigO.of_bound (‖momentScale n‖*C) ?_
  filter_upwards [hC,eventually_gt_atTop (0:ℝ)] with T hct hT
  have he : oscillatoryHalfline T 0 (dampedModel n) -
      momentScale n*(Real.sqrt Real.pi:ℂ)*printedPhase n*((T^(-(n:ℝ)-1/2):ℝ):ℂ) =
      (momentScale n*((T^(-(n:ℝ)-1/2):ℝ):ℂ))*
        (normalizedModel n ((T⁻¹:ℝ):ℂ)-normalizedModel n 0) := by
    rw [oscillatory_damped_exact n T,model_natural_rescale T hT,normalized_model_value n,printedPhase]
    ring
  rw [he, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hT.le _)]
  have hx : T^(-(n:ℝ)-1/2)*T⁻¹=T^(-(n:ℝ)-3/2) := by
    rw [← Real.rpow_neg_one T,← Real.rpow_add hT]
    congr 1; ring
  calc
    _ ≤ (‖momentScale n‖*T^(-(n:ℝ)-1/2))*(C*T⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Real.norm_eq_abs, abs_inv, abs_of_pos hT] using hct
    _ = _ := by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hT.le _),← hx]
      ring


/-- Direct combination of the exact principal model and the genuine
integration-by-parts ladder of the subtracted physical amplitude.
The ladder order is one higher than the model's half-integer index. -/
theorem localized_watson_model (n : ℕ) (f : ℝ → ℂ) (coef : ℂ)
    (J : ℕ → ℝ → ℂ) (df : ℝ → ℂ) (C : ℝ) (hC : 0≤C)
    (hsub : ∀ x>0, f x = coef*dampedModel n x+J 0 x)
    (h : ∀ k<n+1, ∀ x>0, HasDerivAt (J k) (J (k+1) x) x)
    (hi : ∀ T>0, ∀ k≤n+1, IntegrableOn (fun x => J k x*phase T x) (Ioi 0))
    (h₀ : ∀ T>0, ∀ k<n+1, Tendsto ((J k)*phase T) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hTop : ∀ T>0, ∀ k<n+1, Tendsto ((J k)*phase T) atTop (𝓝 0))
    (hn : ∀ x>0, HasDerivAt (J (n+1)) (df x) x)
    (ff : ∀ x>0, ‖J (n+1) x‖≤C*x^(-1/2:ℝ))
    (dd : ∀ x>0, ‖df x‖≤C*x^(-3/2:ℝ))
    (hm : ∀ T>0, ∀ a>0, AEStronglyMeasurable (fun x => df x*phase T x) (volume.restrict (Ioi a)))
    (hl : ∀ T>0, ∀ a>0, Tendsto ((J (n+1))*phase T) (𝓝[>] a) (𝓝 (J (n+1) a*phase T a)))
    (hnTop : ∀ T>0, Tendsto ((J (n+1))*phase T) atTop (𝓝 0)) :
    (fun T : ℝ => oscillatoryHalfline T 0 f -
      coef*momentScale n*(Real.sqrt Real.pi:ℂ)*printedPhase n*((T^(-(n:ℝ)-1/2):ℝ):ℂ))
      =O[atTop] (fun T : ℝ => T^(-(n:ℝ)-3/2)) := by
  have hu : (fun T : ℝ => oscillatoryHalfline T 0 (J 0)) =O[atTop]
      (fun T : ℝ => T^(-(n:ℝ)-3/2)) := by
    refine IsBigO.of_bound (5*C) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    have hR := iterated_singular_remainder_bound T C hT hC (n+1) J df h
      (hi T hT) (h₀ T hT) (hTop T hT) hn ff dd (hm T hT) (hl T hT) (hnTop T hT)
    rw [show (-((n+1:ℕ):ℝ)-1/2)=(-(n:ℝ)-3/2) by push_cast; ring] at hR
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hT.le _)] using hR
  have hM := (damped_phase_asymptotic n).const_mul_left coef
  apply (hM.add hu).congr'
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    have hadd : oscillatoryHalfline T 0 f =
        coef*oscillatoryHalfline T 0 (dampedModel n)+oscillatoryHalfline T 0 (J 0) := by
      unfold oscillatoryHalfline
      have hd : IntegrableOn (fun x => coef*(dampedModel n x*phase T x)) (Ioi 0) := by
        have h1 := damped_power_integrable (modelFrequency T)
          (by simp [modelFrequency,Complex.mul_re]) ((n:ℝ)-1/2) (by
            have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
            linarith)
        have h1c : IntegrableOn (fun x => coef*dampedPower (modelFrequency T) ((n:ℝ)-1/2) x) (Ioi 0) :=
          h1.const_mul coef
        apply IntegrableOn.congr_fun h1c _ measurableSet_Ioi
        intro x hx
        have he : Complex.exp (-(modelFrequency T)*(x:ℂ)) =
            Complex.exp (-(x:ℂ))*phase T x := by
          unfold phase carrier modelFrequency
          rw [← Complex.exp_add]
          congr 1; ring
        unfold dampedPower dampedModel
        dsimp only
        rw [he]
        ring
      calc
        _ = ∫ x in Ioi (0:ℝ), coef*(dampedModel n x*phase T x)+J 0 x*phase T x := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          dsimp only
          rw [hsub x hx]
          ring
        _ = _ := by rw [integral_add hd (hi T hT 0 (by omega)),integral_const_mul]
    rw [hadd]
    ring
  · rfl

#print axioms localized_watson_model
#print axioms oscillatory_damped_exact
#print axioms model_normalized_difference
#print axioms damped_phase_asymptotic
end SAQG.Full.Dynamics.Section30.Watson
