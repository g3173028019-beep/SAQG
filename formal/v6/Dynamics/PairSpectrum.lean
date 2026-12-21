import Dynamics.Analytic
import Dynamics.Shear
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The unequal-mass two-propagator response in dsp:pair, manuscript 45f0de4.
A positive spectral measure is constructed from the Feynman parameter; an
explicit Källén-discriminant density or timelike continuation is not asserted. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology
namespace SAQG.Full.Dynamics

def mix (u a b : ℝ) : ℝ := (1-u)*a+u*b

theorem mix_pos (a b u : ℝ) (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) :
    0 < mix u a b := by
  by_cases h : u = 0
  · simpa [h,mix] using ha
  · unfold mix
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) ha.le)
      (mul_pos (lt_of_le_of_ne hu.1 (Ne.symm h)) hb)

/-- A nonsingular primitive, including the coincident mass case A=B. -/
theorem feynman_parameter (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a⁻¹*b⁻¹ = ∫ u in (0:ℝ)..1, ((mix u a b)^2)⁻¹ := by
  let g := fun u : ℝ => u / (a*mix u a b)
  have H (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt g (((mix u a b)^2)⁻¹) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have hm := (mix_pos a b u ha hb hu).ne'
    have hd : HasDerivAt (fun t : ℝ => a*mix t a b) (a*(b-a)) u := by
      unfold mix
      convert ((((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).mul_const a).add
        ((hasDerivAt_id u).mul_const b)).const_mul a using 1 <;> simp [sub_eq_add_neg,add_comm]
    convert (hasDerivAt_id u).div hd (mul_ne_zero ha.ne' hm) using 1
    · rfl
    · change (mix u a b ^ 2)⁻¹ = (1 * (a*mix u a b) - u*(a*(b-a)))/(a*mix u a b)^2
      field_simp [ha.ne', hm]
      unfold mix
      ring
  have hI : IntervalIntegrable (fun u : ℝ => ((mix u a b)^2)⁻¹) volume 0 1 := by
    have hm : Continuous (fun u : ℝ => mix u a b) := by unfold mix; fun_prop
    refine ((hm.continuousOn.pow 2).inv₀ (fun u hu => pow_ne_zero 2 ?_)).intervalIntegrable
    rw [uIcc_of_le zero_le_one] at hu
    exact (mix_pos a b u ha hb hu).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H hI]
  simp [g,mix,one_div,mul_inv_rev, mul_comm]

/-- Arbitrary shift, not the small-momentum bound used in the calibration DCT. -/
theorem translated_inv_bound (k : ℝ × ℝ) (p d : ℝ) (hd : 0 < d) :
    (magSq (k.1+p,k.2)+d)⁻¹ ≤ (2+2*p^2/d)*(magSq k+d)⁻¹ := by
  have h1 : 0 < magSq k + d := by unfold magSq; positivity
  have h2 : 0 < magSq (k.1+p,k.2)+d := by unfold magSq; positivity
  have hp : 0 ≤ 2*p^2/d := by positivity
  have hsq : magSq k+d ≤ 2*(magSq (k.1+p,k.2)+d)+2*p^2 := by
    unfold magSq
    dsimp only
    nlinarith [sq_nonneg (k.1+2*p),sq_nonneg k.2]
  have h : magSq k+d ≤ (2+2*p^2/d)*(magSq (k.1+p,k.2)+d) := by
    have H := mul_nonneg hp (show 0 ≤ magSq (k.1+p,k.2) by unfold magSq; positivity)
    have E : (2*p^2/d)*d=2*p^2 := by field_simp
    nlinarith
  rw [inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc, mul_one]
  exact (div_le_div_iff₀ h2 h1).2 (by simpa using h)

def pairParameter (m n u : ℝ) : ℝ := mix u (m^2) (n^2)
def parameterFraction (u : ℝ) : ℝ := u*(1-u)
def pairPole (m n u : ℝ) : ℝ := pairParameter m n u / parameterFraction u

theorem pairParameter_floor (m n d u : ℝ) (hm : d ≤ m^2) (hn : d ≤ n^2)
    (hu : u ∈ Icc (0:ℝ) 1) : d ≤ pairParameter m n u := by
  have h1 := mul_nonneg (show 0 ≤ 1-u by linarith [hu.2]) (sub_nonneg.2 hm)
  have h2 := mul_nonneg hu.1 (sub_nonneg.2 hn)
  unfold pairParameter mix
  nlinarith

theorem pairPole_threshold (m n u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    (m+n)^2 ≤ pairPole m n u := by
  have h : 0 < parameterFraction u := by unfold parameterFraction; exact mul_pos hu.1 (by linarith [hu.2])
  apply (le_div_iff₀ h).2
  unfold parameterFraction pairParameter mix
  nlinarith [sq_nonneg ((1-u)*m-u*n)]

theorem pairPole_threshold_attained (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    m/(m+n) ∈ Ioo (0:ℝ) 1 ∧ pairPole m n (m/(m+n)) = (m+n)^2 := by
  have hp : 0 < m+n := by positivity
  have hh : m/(m+n) ∈ Ioo (0:ℝ) 1 := ⟨by positivity, (div_lt_one hp).2 (by linarith)⟩
  refine ⟨hh, ?_⟩
  unfold pairPole
  apply (div_eq_iff (show parameterFraction (m/(m+n)) ≠ 0 by
    unfold parameterFraction
    exact (mul_pos hh.1 (by linarith [hh.2])).ne')).2
  unfold pairParameter parameterFraction mix
  field_simp [hp.ne']
  ring

/-- Angular and squared-radius integral followed by the exact scalar tail. -/
theorem plane_resolvent_square (d : ℝ) (hd : 0 < d) :
    (∫ k : ℝ×ℝ, ((magSq k+d)^2)⁻¹) = Real.pi*d⁻¹ := by
  rw [radial_square_integral (fun t => ((t+d)^2)⁻¹)]
  congr 1
  let f := fun t : ℝ => (t^2)⁻¹
  have eqF (t : ℝ) (ht : t ∈ Ioi d) : f t = t ^ (-2:ℝ) := by
    unfold f
    rw [Real.rpow_neg (hd.trans ht).le, Real.rpow_two]
  have hm : (fun t : ℝ => t+d) '' Ioi (0:ℝ) = Ioi d := by
    ext s
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact lt_add_of_pos_left d (show 0 < u from hu)
    · intro hs
      exact ⟨s-d, show 0 < s-d from sub_pos.2 (show d<s from hs), sub_add_cancel _ _⟩
  have hD : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt (fun t : ℝ => t+d) (1:ℝ) (Ioi 0) t :=
    fun t _ => by simpa using ((hasDerivAt_id t).add_const d).hasDerivWithinAt
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hD
    (add_left_injective d).injOn f
  rw [hm] at H
  simp only [abs_one,one_smul] at H
  change (∫ t in Ioi (0:ℝ), f (t+d)) = d⁻¹
  rw [← H, setIntegral_congr_fun measurableSet_Ioi eqF,
    integral_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hd]
  norm_num [Real.rpow_neg hd.le,Real.rpow_one]

def barePair (m n p : ℝ) (k : ℝ × ℝ) : ℝ :=
  (magSq k+m^2)⁻¹ * (magSq (k.1+p,k.2)+n^2)⁻¹

theorem plane_pair_integrable (m n p : ℝ) (hm : 0 < m) (hn : 0 < n) :
    Integrable (barePair m n p) := by
  let d := min (m^2) (n^2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  let C := 2+2*p^2/d
  have H := (window_integrable d hd).const_mul C
  refine H.mono' (by unfold barePair magSq; fun_prop) ?_
  filter_upwards with k
  have hp1 : 0 < magSq k+d := by unfold magSq; positivity
  have hp2 : 0 < magSq (k.1+p,k.2)+d := by unfold magSq; positivity
  have hb1 : (magSq k+m^2)⁻¹ ≤ (magSq k+d)⁻¹ :=
    inv_anti₀ hp1 (add_le_add_right (min_le_left _ _) _)
  have hb2 : (magSq (k.1+p,k.2)+n^2)⁻¹ ≤ (magSq (k.1+p,k.2)+d)⁻¹ :=
    inv_anti₀ hp2 (add_le_add_right (min_le_right _ _) _)
  have hc := hb2.trans (translated_inv_bound k p d hd)
  change ‖barePair m n p k‖ ≤ C*(magSq k+d)⁻¹^2
  unfold barePair
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold magSq; positivity)]
  calc
    _ ≤ (magSq k+d)⁻¹*(C*(magSq k+d)⁻¹) :=
      mul_le_mul hb1 hc (by unfold magSq; positivity) (by positivity)
    _ = _ := by ring

/-- Fubini and translation apply to integrable kernels for every real p. -/
theorem plane_pair_feynman (m n p : ℝ) (hm : 0 < m) (hn : 0 < n) :
    (∫ k, barePair m n p k) =
      Real.pi * (∫ u in (0:ℝ)..1, (pairParameter m n u+parameterFraction u*p^2)⁻¹) := by
  let U := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  let F := fun q : (ℝ×ℝ)×ℝ =>
    ((mix q.2 (magSq q.1+m^2) (magSq (q.1.1+p,q.1.2)+n^2))^2)⁻¹
  let I : Measure ((ℝ×ℝ)×ℝ) := (volume : Measure (ℝ×ℝ)).prod U
  let d := min (m^2) (n^2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  let C := 2+2*p^2/d
  have hC : 1 ≤ C := by unfold C; linarith [show 0 ≤ 2*p^2/d by positivity]
  have hCU : Integrable (fun _ : ℝ => (1:ℝ)) U := integrable_const _
  have hw : Integrable (fun q : (ℝ×ℝ)×ℝ => C^2*(magSq q.1+d)⁻¹^2) I := by
    simpa only [mul_one] using ((window_integrable d hd).const_mul (C^2)).mul_prod hCU
  have hAE : ∀ᵐ q ∂I, q.2 ∈ Ioc (0:ℝ) 1 := by
    refine (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2 ?_
    exact Eventually.of_forall (fun _ => ae_restrict_mem measurableSet_Ioc)
  have hFi : Integrable F I := by
    refine hw.mono' (by unfold F mix magSq; fun_prop) ?_
    filter_upwards [hAE] with q hu
    have hu' : q.2 ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
    have hA : 0 < magSq q.1+m^2 := by unfold magSq; positivity
    have hB : 0 < magSq (q.1.1+p,q.1.2)+n^2 := by unfold magSq; positivity
    let a := magSq q.1+m^2
    let b := magSq (q.1.1+p,q.1.2)+n^2
    have h0 : 0 < magSq q.1+d := by unfold magSq; positivity
    have h0' : 0 < magSq (q.1.1+p,q.1.2)+d := by unfold magSq; positivity
    have hCc : 0 < C := by linarith
    have ht := translated_inv_bound q.1 p d hd
    have hB' : (magSq q.1+d)/C ≤ b := by
      apply (div_le_iff₀ hCc).2
      rw [inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc,mul_one] at ht
      rw [mul_comm b C]
      have ht' := (div_le_div_iff₀ h0' h0).1 ht
      rw [one_mul] at ht'
      exact ht'.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (min_le_right (m^2) (n^2)) _) hCc.le)
    have hA' : (magSq q.1+d)/C ≤ a := by
      exact (div_le_self h0.le hC).trans (add_le_add_right (min_le_left _ _) _)
    have hL : (magSq q.1+d)/C ≤ mix q.2 a b := by
      have h1 := mul_nonneg (show 0 ≤ 1-q.2 by linarith [hu'.2]) (sub_nonneg.2 hA')
      have h2 := mul_nonneg hu'.1 (sub_nonneg.2 hB')
      unfold mix
      nlinarith
    have hmix : 0 < mix q.2 a b := mix_pos a b q.2 hA hB hu'
    have hInv := inv_anti₀ (div_pos h0 hCc) hL
    change ‖((mix q.2 a b)^2)⁻¹‖ ≤ C^2*(magSq q.1+d)⁻¹^2
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← inv_pow]
    rw [inv_div, div_eq_mul_inv] at hInv
    simpa only [mul_pow] using pow_le_pow_left₀ (inv_nonneg.2 hmix.le) hInv 2
  calc
    (∫ k, barePair m n p k) = ∫ k, ∫ u, F (k,u) ∂U := by
      apply integral_congr_ae
      filter_upwards with k
      change barePair m n p k = ∫ u in Ioc (0:ℝ) 1, F (k,u)
      rw [← intervalIntegral.integral_of_le zero_le_one]
      apply feynman_parameter <;> unfold magSq <;> positivity
    _ = ∫ q, F q ∂I := (integral_prod _ hFi).symm
    _ = ∫ u, ∫ k, F (k,u) ∂volume ∂U := integral_prod_symm _ hFi
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ))
        (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with u hu
      let e := pairParameter m n u+parameterFraction u*p^2
      have he : 0 < e := by
        have h := mix_pos (m^2) (n^2) u (by positivity) (by positivity) ⟨hu.1.le,hu.2⟩
        have H : 0 ≤ parameterFraction u := by
          unfold parameterFraction
          exact mul_nonneg hu.1.le (by linarith [hu.2])
        exact add_pos_of_pos_of_nonneg h (mul_nonneg H (sq_nonneg p))
      change (∫ k : ℝ×ℝ, F (k,u)) = Real.pi*e⁻¹
      have hf (k : ℝ×ℝ) :
          F (k,u) = (((magSq (k.1+u*p,k.2))+e)^2)⁻¹ := by
        unfold F e pairParameter parameterFraction mix magSq
        dsimp
        congr 2
        ring
      simp_rw [hf]
      calc
        _ = ∫ k : ℝ×ℝ, (fun y : ℝ×ℝ => ((magSq y+e)^2)⁻¹) (k+(u*p,0)) := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun k => by simp [magSq])
        _ = _ := by
          rw [integral_add_right_eq_self (fun y : ℝ×ℝ => ((magSq y+e)^2)⁻¹) (u*p,0)]
          exact plane_resolvent_square e he

def parameterMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

theorem parameter_ae : ∀ᵐ u ∂parameterMeasure, u ∈ Ioo (0:ℝ) 1 := by
  have H : NullSingletonClass parameterMeasure := by unfold parameterMeasure; infer_instance
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ))
    (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1)),
    parameterMeasure.ae_ne (1:ℝ)] with u hu hn
  exact ⟨hu.1,lt_of_le_of_ne hu.2 hn⟩

def pairWeightDensity (m n W u : ℝ) : ENNReal := ENNReal.ofReal (W / pairParameter m n u)

def pairParameterMass (m n W : ℝ) : Measure ℝ :=
  parameterMeasure.withDensity (pairWeightDensity m n W)

def pairSpectrumMeasure (m n W : ℝ) : Measure ℝ :=
  (pairParameterMass m n W).map (pairPole m n)

theorem pair_density_measurable (m n W : ℝ) : Measurable (pairWeightDensity m n W) := by
  unfold pairWeightDensity pairParameter mix
  fun_prop

theorem pair_pole_measurable (m n : ℝ) : Measurable (pairPole m n) := by
  unfold pairPole pairParameter mix parameterFraction
  fun_prop

theorem pair_parameter_finite (m n W : ℝ) (hm : 0 < m) (hn : 0 < n) (hW : 0 ≤ W) :
    IsFiniteMeasure (pairParameterMass m n W) := by
  let d := min (m^2) (n^2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hfin : IsFiniteMeasure parameterMeasure := by unfold parameterMeasure; infer_instance
  have hle : pairParameterMass m n W ≤ ENNReal.ofReal (W/d) • parameterMeasure := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [parameter_ae] with u hu
    have h := pairParameter_floor m n d u (min_le_left _ _) (min_le_right _ _) ⟨hu.1.le,hu.2.le⟩
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hW hd h)
  have hT : IsFiniteMeasure (ENNReal.ofReal (W/d) • parameterMeasure) :=
    ⟨by
      rw [smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  exact isFiniteMeasure_of_le _ hle

theorem pair_measure_gap (m n W : ℝ) :
    ∀ᵐ s ∂pairSpectrumMeasure m n W, (m+n)^2 ≤ s := by
  unfold pairSpectrumMeasure
  rw [ae_map_iff (pair_pole_measurable m n).aemeasurable
    (measurableSet_Ici : MeasurableSet (Ici ((m+n)^2)))]
  have H := (withDensity_absolutelyContinuous parameterMeasure (pairWeightDensity m n W)).ae_le
  apply H
  filter_upwards [parameter_ae] with u hu
  exact pairPole_threshold m n u hu

def positivePairMeasure (m n W : ℝ) (hm : 0 < m) (hn : 0 < n) (hW : 0 ≤ W) :
    PositiveShearMeasure where
  mu := pairSpectrumMeasure m n W
  finite := by
    have h := pair_parameter_finite m n W hm hn hW
    exact (pairParameterMass m n W).isFiniteMeasure_map (pairPole m n)
  minGap := (m+n)^2
  gap_pos := by positivity
  gap := pair_measure_gap m n W

/-- Actual pushforward: each positive spectral summand reproduces its
complete off-shell integrand, with the written threshold. -/
theorem positive_pair_response (m n W z : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hW : 0 ≤ W) (hz : 0 ≤ z) :
    (positivePairMeasure m n W hm hn hW).response z =
      W * (∫ u in (0:ℝ)..1, (pairParameter m n u+parameterFraction u*z)⁻¹) := by
  unfold PositiveShearMeasure.response
  change (∫ s, s/(s+z) ∂pairSpectrumMeasure m n W) = _
  unfold pairSpectrumMeasure
  have hMeas : Measurable (fun s : ℝ => s/(s+z)) := by fun_prop
  rw [integral_map (pair_pole_measurable m n).aemeasurable hMeas.aestronglyMeasurable]
  unfold pairParameterMass
  rw [integral_withDensity_eq_integral_toReal_smul (pair_density_measurable m n W)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [parameter_ae] with u hu
  have hL : 0 < pairParameter m n u :=
    mix_pos _ _ _ (by positivity) (by positivity) ⟨hu.1.le,hu.2.le⟩
  have hf : 0 < parameterFraction u := by
    unfold parameterFraction
    exact mul_pos hu.1 (by linarith [hu.2])
  have hsum : 0 < pairParameter m n u+parameterFraction u*z := by positivity
  have hsum' : 0 < pairParameter m n u/parameterFraction u+z := by positivity
  simp only [pairWeightDensity, ENNReal.toReal_ofReal (div_nonneg hW hL.le), smul_eq_mul,
    pairPole]
  field_simp [hL.ne',hf.ne',hsum.ne',hsum'.ne']

#print axioms plane_pair_feynman
#print axioms pairPole_threshold
#print axioms pairPole_threshold_attained
#print axioms positive_pair_response

end SAQG.Full.Dynamics
