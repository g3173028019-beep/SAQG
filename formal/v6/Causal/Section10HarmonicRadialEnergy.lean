import Causal.Section10HarmonicOrientation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.L2Space

/-! §10.4 actual radial form below the log-polar map. The proof accepts
the absolutely continuous radial representative through its literal
FTC identity and the two weighted L² form terms. These are not analytic
continuation assumptions. -/
open MeasureTheory Filter Set
open scoped ENNReal
namespace SAQG.Causal.Section10
set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

def radialHalfDensityEnergy (h : ℝ → H) (t : ℝ) : H := (Real.exp t:ℝ) • h t

def RadialHarmonicForm (h : ℝ → H) (v : ℝ → H) : Prop :=
  Continuous h ∧ MemLp v 2 volume ∧
    (∀ a b : ℝ, h b - h a = ∫ t in a..b, v t) ∧
    MemLp (fun t => (Real.exp t:ℝ) • radialHalfDensityEnergy h t) 2 volume

omit [CompleteSpace H] in
theorem actual_radial_form_negative_end_bound
    (h v : ℝ → H) (M : RadialHarmonicForm h v) (x : ℝ) (hx : x≤0) :
    ‖h x‖ ≤ ‖h 0‖ + Real.sqrt (-x) * Real.sqrt (∫ y, ‖v y‖^2) := by
  have vp := M.2.1
  let μ : Measure ℝ := volume.restrict (Ioc x 0)
  have MI : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have U : MemLp (fun _ : ℝ => (1:ℝ)) 2 μ := memLp_const 1
  have V : MemLp (fun t => ‖v t‖) 2 μ := (vp.restrict _).norm
  have hh : (2:ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have B := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hh
    (f:=fun _ => (1:ℝ)) (g:=fun t => ‖v t‖)
    (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa using U) (by simpa using V)
  norm_num only [one_mul, Real.one_rpow, Real.rpow_two] at B
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at B
  have uv : (∫ _ : ℝ, (1:ℝ) ∂μ)= -x := by
    simp [μ, measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (neg_nonneg.mpr hx)]
  rw [uv] at B
  have I : Integrable (fun t => ‖v t‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm vp.aestronglyMeasurable).mp vp
  have Vle : (∫ t, ‖v t‖^2 ∂μ) ≤ ∫ t, ‖v t‖^2 :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => sq_nonneg _) I
  have L : ‖h x - h 0‖ ≤ Real.sqrt (-x) * Real.sqrt (∫ y, ‖v y‖^2) := by
    rw [← norm_neg, neg_sub, M.2.2.1 x 0, intervalIntegral.integral_of_le hx]
    exact (norm_integral_le_integral_norm _).trans
      (B.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt Vle) (Real.sqrt_nonneg _)))
  have Q : ‖h x‖ ≤ ‖h x-h 0‖+‖h 0‖ := by
    convert norm_add_le (h x-h 0) (h 0) using 1
    rw [sub_add_cancel]
  linarith

omit [CompleteSpace H] in
theorem actual_harmonic_forms_give_physical_strip
    (h v : ℝ → H) (M : RadialHarmonicForm h v) :
    PhysicalStripMoments (radialHalfDensityEnergy h) := by
  intro b b0 b1
  let d : ℝ := (1-b)/2
  have dp : 0<d := by dsimp [d]; linarith
  let A := ‖h 0‖
  let B := Real.sqrt (∫ y, ‖v y‖^2)
  have Ap : 0≤A := norm_nonneg _
  have Bp : 0≤B := Real.sqrt_nonneg _
  have hg : Continuous (radialHalfDensityEnergy h) := Real.continuous_exp.smul M.1
  have cA : Continuous (fun t : ℝ => Real.exp (b*|t|)*‖radialHalfDensityEnergy h t‖) := by
    fun_prop
  have ag := cA.aestronglyMeasurable (μ:=volume)
  have N : IntegrableOn (fun t : ℝ => Real.exp (b*|t|)*‖radialHalfDensityEnergy h t‖) (Iic 0) := by
    have K := (integrableOn_exp_mul_Iic dp 0).const_mul (A+(1+d⁻¹)*B)
    refine K.mono' ag.restrict ?_
    rw [ae_restrict_iff' measurableSet_Iic]
    filter_upwards with t ht
    have t0 : t≤0 := ht
    have e1 : 1 ≤ Real.exp (d*(-t)) := Real.one_le_exp (mul_nonneg dp.le (neg_nonneg.mpr t0))
    have e2 : -t ≤ d⁻¹*Real.exp (d*(-t)) :=
      (le_inv_mul_iff₀ dp).2 (by linarith [Real.add_one_le_exp (d*(-t))])
    have e3 : Real.sqrt (-t) ≤ 1+(-t) := by
      nlinarith [Real.sq_sqrt (neg_nonneg.mpr t0),Real.sqrt_nonneg (-t),
        sq_nonneg (Real.sqrt (-t)-1)]
    have e4 : ‖h t‖ ≤ (A+(1+d⁻¹)*B)*Real.exp (d*(-t)) := by
      have H := actual_radial_form_negative_end_bound h v M t t0
      change ‖h t‖≤A+Real.sqrt (-t)*B at H
      refine H.trans ?_
      have e45 : Real.sqrt (-t) ≤ (1+d⁻¹)*Real.exp (d*(-t)) := by
        rw [add_mul, one_mul]
        linarith
      have hmul := mul_le_mul_of_nonneg_right e45 Bp
      rw [mul_comm ((1+d⁻¹)*Real.exp _) B] at hmul
      calc
        _ ≤ A*Real.exp (d*(-t))+B*((1+d⁻¹)*Real.exp (d*(-t))) :=
          add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left e1 Ap) hmul
        _ = _ := by ring
    rw [Real.norm_of_nonneg (by positivity), radialHalfDensityEnergy, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add, abs_of_nonpos t0]
    calc
      _ ≤ Real.exp (b*(-t)+t)*((A+(1+d⁻¹)*B)*Real.exp (d*(-t))) :=
        mul_le_mul_of_nonneg_left e4 (Real.exp_pos _).le
      _ = _ := by
        rw [mul_left_comm,← Real.exp_add]
        congr 2
        dsimp [d]
        ring
  have P : IntegrableOn (fun t : ℝ => Real.exp (b*|t|)*‖radialHalfDensityEnergy h t‖) (Ioi 0) := by
    let μ : Measure ℝ := volume.restrict (Ioi 0)
    have L : MemLp (fun t : ℝ => Real.exp ((b-1)*t)) 2 μ := by
      apply (memLp_two_iff_integrable_sq ((by fun_prop : Continuous (fun t : ℝ =>
        Real.exp ((b-1)*t))).aestronglyMeasurable)).2
      have E : (fun t : ℝ => Real.exp ((b-1)*t)^2) =
          (fun t : ℝ => Real.exp ((2*(b-1))*t)) := by
        funext t
        rw [← Real.exp_natCast_mul]
        push_cast
        congr 1
        ring
      change IntegrableOn (fun t : ℝ => Real.exp ((b-1)*t)^2) (Ioi 0)
      rw [E]
      exact integrableOn_exp_mul_Ioi (a:=2*(b-1)) (by linarith) 0
    have H := (M.2.2.2.restrict (Ioi 0)).norm
    have QQ : Integrable (fun t : ℝ =>
        Real.exp ((b-1)*t)*‖(Real.exp t:ℝ) • radialHalfDensityEnergy h t‖) μ :=
      L.integrable_mul H
    exact QQ.congr (by
      change ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
        Real.exp ((b-1)*t)*‖(Real.exp t:ℝ) • radialHalfDensityEnergy h t‖ =
          Real.exp (b*|t|)*‖radialHalfDensityEnergy h t‖
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t ht
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc,← Real.exp_add,
        abs_of_nonneg ht.le]
      congr 2
      ring)
  rw [← integrableOn_univ,← Iic_union_Ioi]
  exact N.union P

theorem original_harmonic_form_no_sharp_positive_orientation
    (h v : ℝ → H) (M : RadialHarmonicForm h v)
    (E : (fun x : ℝ => portFourierContinuation (radialHalfDensityEnergy h) (x:ℂ)) =ᵐ[volume.restrict (Iio 0)] 0) :
    radialHalfDensityEnergy h=0 :=
  original_sharp_positive_harmonic_orientation_impossible _ (Real.continuous_exp.smul M.1)
    (actual_harmonic_forms_give_physical_strip h v M) E


theorem original_harmonic_forms_folded_boost_impossible
    (h k v w : ℝ → H) (Mh : RadialHarmonicForm h v) (Mk : RadialHarmonicForm k w)
    (β : ℝ) (hb : β≠0)
    (E : (fun x : ℝ => portFourierContinuation (radialHalfDensityEnergy k) (x:ℂ)) =ᵐ[volume]
      fun x => unfoldedRadialPhase β ((|x|:ℝ):ℂ) •
        portFourierContinuation (radialHalfDensityEnergy h) (x:ℂ)) :
    radialHalfDensityEnergy h=0 :=
  original_folded_harmonic_boost_impossible _ _ (Real.continuous_exp.smul Mh.1)
    (Real.continuous_exp.smul Mk.1) (actual_harmonic_forms_give_physical_strip h v Mh)
    (actual_harmonic_forms_give_physical_strip k w Mk) β hb E

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.actual_radial_form_negative_end_bound
#print axioms SAQG.Causal.Section10.actual_harmonic_forms_give_physical_strip
#print axioms SAQG.Causal.Section10.original_harmonic_form_no_sharp_positive_orientation

#print axioms SAQG.Causal.Section10.original_harmonic_forms_folded_boost_impossible
