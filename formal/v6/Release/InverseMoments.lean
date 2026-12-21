import Release.MetricContinuum
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The actual positive clamped and released measures in rev:released and
rev:inverse. No Taylor expansion or prior finiteness of a released inverse
moment is assumed. The continuum redistribution test refers to the inverse
spectral measure, not to the released measure. -/
namespace SAQG.Release.InverseMoments
open MeasureTheory Set Filter
open scoped Topology Interval

/-- Real positive-axis restriction of the clamped spectral response. -/
noncomputable def clampedReal (P : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ y, y/(y+z) ∂P

/-- Unified resolvent kernels; at zero `k=0,1` give the first two inverse moments. -/
noncomputable def kernel (k : ℕ) (z y : ℝ) : ℝ := (y^k*(y+z))⁻¹

noncomputable def moment (P : Measure ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  ∫ y, kernel k z y ∂P

private theorem measurable_kernel (k : ℕ) (z : ℝ) : Measurable (kernel k z) := by
  unfold kernel
  fun_prop

private theorem kernel_nonneg (k : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 < y) :
    0 ≤ kernel k z y := by unfold kernel; positivity

private theorem kernel_antitone (k : ℕ) {z₁ z₂ y : ℝ}
    (hy : 0 < y) (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) :
    kernel k z₂ y ≤ kernel k z₁ y := by
  unfold kernel
  simpa only [one_div] using
    (one_div_le_one_div_of_le (by positivity : 0 < y^k*(y+z₁))
      (mul_le_mul_of_nonneg_left (show y+z₁ ≤ y+z₂ by linarith only [hz]) (by positivity : 0 ≤ y^k)))

private theorem kernel_continuousAt (k : ℕ) {z y : ℝ} (hy : 0 < y) (hz : 0 ≤ z) :
    ContinuousAt (fun w => kernel k w y) z := by
  apply (show ContinuousAt (fun w : ℝ => y^k*(y+w)) z from by fun_prop).inv₀
  positivity

private theorem kernel_zero_index (z y : ℝ) : kernel 0 z y = (y+z)⁻¹ := by
  simp [kernel]

/-- Direct comparison, not just identification by a formal restriction. -/
theorem clampedReal_eq_re (P : Measure ℝ) (z : ℝ) :
    clampedReal P z = (MetricContinuum.clampedResponse P (z:ℂ)).re := by
  unfold clampedReal MetricContinuum.clampedResponse
  have he : (fun t : ℝ => (t:ℂ)/((t:ℂ)+(z:ℂ))) = fun t => ((t/(t+z):ℝ):ℂ) := by
    funext t
    push_cast
    rfl
  rw [he, integral_complex_ofReal, Complex.ofReal_re]

private theorem kernel_integrable_gapped (P : Measure ℝ) [IsFiniteMeasure P]
    (a : ℝ) (ha : 0 < a) (hP : ∀ᵐ y ∂P, a ≤ y)
    (k : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    Integrable (kernel k z) P := by
  apply (integrable_const ((a^k*a)⁻¹ : ℝ)).mono' (measurable_kernel k z).aestronglyMeasurable
  filter_upwards [hP] with y hy
  have hy' := ha.trans_le hy
  rw [Real.norm_of_nonneg (kernel_nonneg k hz hy')]
  rw [kernel, ← one_div, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul (pow_le_pow_left₀ ha.le hy _) (by linarith) ha.le (by positivity)

private theorem moment_tendsto_zero (P : Measure ℝ) (hP : ∀ᵐ y ∂P, 0 < y)
    (k : ℕ) (h₀ : Integrable (kernel k 0) P) :
    Tendsto (moment P k) (𝓝[>] (0:ℝ)) (𝓝 (moment P k 0)) := by
  have hp : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  refine tendsto_integral_filter_of_dominated_convergence (kernel k 0) (.of_forall fun z =>
    (measurable_kernel k z).aestronglyMeasurable) ?_ h₀ ?_
  · filter_upwards [hp] with z hz
    filter_upwards [hP] with y hy
    rw [Real.norm_of_nonneg (kernel_nonneg k hz.le hy)]
    exact kernel_antitone k hy le_rfl hz.le
  · filter_upwards [hP] with y hy
    exact (kernel_continuousAt k hy le_rfl).tendsto.mono_left nhdsWithin_le_nhds

private theorem moment_difference (P : Measure ℝ) (hP : ∀ᵐ y ∂P, 0 < y)
    (k : ℕ) {z : ℝ} (hz : 0 < z)
    (h₀ : Integrable (kernel k 0) P) (hzI : Integrable (kernel k z) P) :
    Integrable (kernel (k+1) z) P ∧
      moment P (k+1) z = (moment P k 0 - moment P k z)/z := by
  have he : kernel (k+1) z =ᵐ[P] fun y => (kernel k 0 y - kernel k z y)/z := by
    filter_upwards [hP] with y hy
    simp only [kernel, pow_succ, add_zero]
    field_simp [hy.ne', hz.ne', (show 0 < y+z by positivity).ne']
    ring
  refine ⟨((h₀.sub hzI).div_const z).congr he.symm, ?_⟩
  unfold moment
  rw [integral_congr_ae he, integral_div, integral_sub h₀ hzI]

private theorem clampedReal_eq_one_sub (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : ∀ᵐ y ∂P, 0 < y) {z : ℝ} (hz : 0 ≤ z)
    (hzI : Integrable (kernel 0 z) P) :
    clampedReal P z = 1-z*moment P 0 z := by
  unfold clampedReal moment
  have he : (fun y : ℝ => y/(y+z)) =ᵐ[P] (fun y => 1-z*kernel 0 z y) := by
    filter_upwards [hP] with y hy
    rw [kernel_zero_index]
    field_simp [(show 0 < y+z by positivity).ne']
    ring
  rw [integral_congr_ae he, integral_sub (integrable_const 1) (hzI.const_mul z),
    integral_const_mul, integral_const]
  simp

private theorem clampedReal_tendsto_one (P : Measure ℝ) [IsProbabilityMeasure P]
    (a : ℝ) (ha : 0 < a) (hP : ∀ᵐ y ∂P, a ≤ y) :
    Tendsto (clampedReal P) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hp := hP.mono fun _ hy => ha.trans_le hy
  have hu := moment_tendsto_zero P hp 0 (kernel_integrable_gapped P a ha hP 0 0 le_rfl)
  have hz : Tendsto (fun z : ℝ => z) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hc := tendsto_const_nhds (x := (1:ℝ)).sub (hz.mul hu)
  rw [zero_mul, sub_zero] at hc
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with z hz
  have hz' : 0 ≤ z := (mem_Ioi.mp hz).le
  exact (clampedReal_eq_one_sub P hp hz' (kernel_integrable_gapped P a ha hP 0 z hz')).symm

/-- A finite limit of positive resolvents recovers actual Bochner
integrability of their zero-offset kernel by monotone convergence. -/
theorem integrable_at_zero_of_finite_limit (N : Measure ℝ)
    (hN : ∀ᵐ y ∂N, 0 < y) (k : ℕ) (L : ℝ)
    (hpos : ∀ z > 0, Integrable (kernel k z) N)
    (hlim : Tendsto (moment N k) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Integrable (kernel k 0) N ∧ moment N k 0 = L := by
  let δ (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hδpos (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδmono : Antitone δ := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hδ : Tendsto δ atTop (𝓝[>] (0:ℝ)) := by
    rw [nhdsWithin, tendsto_inf]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      tendsto_principal.mpr (.of_forall hδpos)⟩
  have hM : Tendsto (fun j => ∫⁻ y, ENNReal.ofReal (kernel k (δ j) y) ∂N) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (kernel k 0 y) ∂N)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun j => (measurable_kernel k (δ j)).aemeasurable.ennreal_ofReal
    · filter_upwards [hN] with y hy i j hij
      exact ENNReal.ofReal_le_ofReal (kernel_antitone k hy (hδpos j).le (hδmono hij))
    · filter_upwards [hN] with y hy
      exact (ENNReal.continuous_ofReal.tendsto _).comp <|
        (kernel_continuousAt k hy le_rfl).tendsto.comp (hδ.mono_right nhdsWithin_le_nhds)
  have hL : Tendsto (fun j => ∫⁻ y, ENNReal.ofReal (kernel k (δ j) y) ∂N) atTop
      (𝓝 (ENNReal.ofReal L)) := by
    apply ((ENNReal.continuous_ofReal.tendsto _).comp (hlim.comp hδ)).congr
    intro j
    exact ofReal_integral_eq_lintegral_ofReal (hpos _ (hδpos j))
      (hN.mono fun y hy => kernel_nonneg k (hδpos j).le hy)
  have heq := tendsto_nhds_unique hM hL
  have hi : Integrable (kernel k 0) N := by
    refine ⟨(measurable_kernel k 0).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hN.mono fun y hy => kernel_nonneg k le_rfl hy), heq]
    exact ENNReal.ofReal_lt_top
  exact ⟨hi, tendsto_nhds_unique (moment_tendsto_zero N hN k hi) hlim⟩

/-- With only convergence at one positive argument, the Stieltjes
continuum tends to zero at infinity. -/
theorem released_tail_vanishes (N : Measure ℝ)
    (hN : ∀ᵐ y ∂N, 0 < y) (hN₁ : Integrable (kernel 0 1) N) :
    Tendsto (moment N 0) atTop (𝓝 0) := by
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := N) (l := atTop)
    (F := fun z => kernel 0 z) (f := fun _ => (0:ℝ)) (kernel 0 1)
    (.of_forall fun z => (measurable_kernel 0 z).aestronglyMeasurable) ?_ hN₁ ?_
  · change Tendsto (fun z : ℝ => ∫ (y : ℝ), kernel 0 z y ∂N) atTop (𝓝 0)
    simpa only [integral_zero] using ht
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with z hz
    filter_upwards [hN] with y hy
    rw [Real.norm_of_nonneg (kernel_nonneg 0 (zero_le_one.trans hz) hy)]
    exact kernel_antitone 0 hy zero_le_one hz
  · filter_upwards [hN] with y _
    simp only [kernel_zero_index]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)

/-- The instantaneous compliance term in the positive released
representation vanishes for any `K→+∞` (in particular the assumed growing
log law), independently of any inverse moment at the origin. -/
theorem no_instantaneous_compliance (N : Measure ℝ) (K : ℝ → ℝ) (F d : ℝ)
    (hF : 0 < F) (hN : ∀ᵐ y ∂N, 0 < y) (hN₁ : Integrable (kernel 0 1) N)
    (hK : Tendsto K atTop atTop)
    (hD : ∀ z > 0, (K z)⁻¹ = d + (F*z)⁻¹ + moment N 0 z) :
    d = 0 := by
  have hpole : Tendsto (fun z : ℝ => (F*z)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hF)
  have htail := released_tail_vanishes N hN hN₁
  have hs := (tendsto_const_nhds (x := d)).add hpole |>.add htail
  rw [add_zero, add_zero] at hs
  have hleft : Tendsto (fun z => (K z)⁻¹) atTop (𝓝 d) := hs.congr' <| by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact (hD z hz).symm
  exact tendsto_nhds_unique hleft (tendsto_inv_atTop_zero.comp hK)

/-- First and second inverse moments in rev:inverse. The massive measure
can be gapless a priori: positivity plus the two finite limits proves
both inverse kernels integrable. For this gapped clamped response the
massless pole normalization is exactly `1/F`. -/
theorem released_inverse_moments (P N : Measure ℝ) [IsProbabilityMeasure P]
    (a F : ℝ) (ha : 0 < a) (hF : 0 < F) (hP : ∀ᵐ y ∂P, a ≤ y)
    (hN : ∀ᵐ y ∂N, 0 < y)
    (hNint : ∀ z > 0, Integrable (kernel 0 z) N)
    (hD : ∀ z > 0, (F*z*clampedReal P z)⁻¹ = (F*z)⁻¹ + moment N 0 z) :
    Integrable (kernel 0 0) N ∧ moment N 0 0 = moment P 0 0/F ∧
    Integrable (kernel 1 0) N ∧ moment N 1 0 = (moment P 1 0 - (moment P 0 0)^2)/F := by
  have hp := hP.mono fun _ hy => ha.trans_le hy
  have hpi := kernel_integrable_gapped P a ha hP
  have hU := moment_tendsto_zero P hp 0 (hpi 0 0 le_rfl)
  have hH := clampedReal_tendsto_one P a ha hP
  have hHnz : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), clampedReal P z ≠ 0 :=
    (hH.eventually (Ioi_mem_nhds (show 0 < (1:ℝ) from zero_lt_one))).mono fun _ hz =>
      (mem_Ioi.mp hz).ne'
  have hdif : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), moment N 0 z = moment P 0 z/(F*clampedReal P z) := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hHnz] with z hz hHz
    have hpz : 0 < z := hz
    have hh := clampedReal_eq_one_sub P hp hpz.le (hpi 0 z hpz.le)
    have he := hD z hpz
    field_simp [hF.ne', hpz.ne', hHz] at he ⊢
    apply mul_left_cancel₀ hpz.ne'
    linear_combination -he -hh
  have hlim1 : Tendsto (moment N 0) (𝓝[>] (0:ℝ)) (𝓝 (moment P 0 0/F)) := by
    have ht := hU.div (hH.const_mul F) (by simpa only [mul_one] using hF.ne')
    rw [mul_one] at ht
    exact ht.congr' (hdif.mono fun _ hz => hz.symm)
  obtain ⟨hi1, he1⟩ := integrable_at_zero_of_finite_limit N hN 0 _ hNint hlim1
  have hi2 (z : ℝ) (hz : 0 < z) := moment_difference N hN 0 hz hi1 (hNint z hz)
  have hv := moment_tendsto_zero P hp 1 (hpi 1 0 le_rfl)
  have hlim2 : Tendsto (moment N 1) (𝓝[>] (0:ℝ))
      (𝓝 ((moment P 1 0 - (moment P 0 0)^2)/F)) := by
    have ht := (hv.sub (hU.const_mul (moment P 0 0))).div (hH.const_mul F)
      (by simpa only [mul_one] using hF.ne')
    rw [mul_one, ← pow_two] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hHnz, hdif]
      with z hz hHz hd
    have hpz : 0 < z := hz
    have hh := clampedReal_eq_one_sub P hp hpz.le (hpi 0 z hpz.le)
    change (moment P 1 z - moment P 0 0 * moment P 0 z) / (F * clampedReal P z) = moment N 1 z
    have hPd : moment P 1 z = (moment P 0 0 - moment P 0 z)/z :=
      (moment_difference P hp 0 hpz (hpi 0 0 le_rfl) (hpi 0 z hpz.le)).2
    rw [(hi2 z hpz).2, he1, hd, hPd]
    field_simp [hF.ne', hpz.ne', hHz]
    linear_combination -(moment P 0 0) * hh
  obtain ⟨hi2', he2⟩ := integrable_at_zero_of_finite_limit N hN 1 _ (fun z hz => (hi2 z hz).1) hlim2
  exact ⟨hi1, he1, hi2', he2⟩

#print axioms clampedReal_eq_re
#print axioms integrable_at_zero_of_finite_limit
#print axioms released_tail_vanishes
#print axioms no_instantaneous_compliance
#print axioms released_inverse_moments

/-- The positive-axis massless residue is `1/F`, obtained from the same
measured clamped response, not from an expansion of the propagator. -/
theorem massless_residue (P : Measure ℝ) [IsProbabilityMeasure P]
    (a F : ℝ) (ha : 0 < a) (hF : 0 < F) (hP : ∀ᵐ y ∂P, a ≤ y) :
    Tendsto (fun z : ℝ => z*(F*z*clampedReal P z)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 F⁻¹) := by
  have hH := clampedReal_tendsto_one P a ha hP
  have hnz : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), 0 < clampedReal P z :=
    hH.eventually (Ioi_mem_nhds zero_lt_one)
  have ht := (hH.const_mul F).inv₀ (by simpa only [mul_one] using hF.ne')
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hnz] with z hz hh
  field_simp [hF.ne', (mem_Ioi.mp hz).ne', hh.ne']

/-- Combining the measured high-energy response with the low-energy
inversion removes the instantaneous compliance and recovers both
finite moments in one theorem for the same released measure. -/
theorem inverse_moments_from_measured_response (P N : Measure ℝ) [IsProbabilityMeasure P]
    (K : ℝ → ℝ) (a F d : ℝ) (ha : 0 < a) (hF : 0 < F)
    (hP : ∀ᵐ y ∂P, a ≤ y) (hN : ∀ᵐ y ∂N, 0 < y)
    (hNint : ∀ z > 0, Integrable (kernel 0 z) N)
    (hHigh : Tendsto K atTop atTop)
    (hK : ∀ z > 0, K z = F*z*clampedReal P z)
    (hD : ∀ z > 0, (K z)⁻¹ = d + (F*z)⁻¹ + moment N 0 z) :
    d = 0 ∧ Integrable (kernel 0 0) N ∧ moment N 0 0 = moment P 0 0/F ∧
    Integrable (kernel 1 0) N ∧ moment N 1 0 = (moment P 1 0 - (moment P 0 0)^2)/F := by
  have hd := no_instantaneous_compliance N K F d hF hN (hNint 1 zero_lt_one) hHigh hD
  refine ⟨hd, released_inverse_moments P N a F ha hF hP hN hNint ?_⟩
  intro z hz
  rw [← hK z hz, hD z hz, hd, zero_add]

/-- Start from convergence at positive Euclidean argument and the massless
inverse slope, not finite total inverse spectral mass. The positive integral
increases monotonically to its true mass (including any finite atoms). The
instantaneous inverse fraction `r` here is distinct from the compliance `d`
of the released propagator. -/
theorem inverse_spectral_mass (μ : Measure ℝ) (K : ℝ → ℝ) (r F : ℝ)
    (hμ : ∀ᵐ y ∂μ, 0 < y) (hr : r ≤ F)
    (hfinite : ∀ z > 0, Integrable (fun y : ℝ => y/(y+z)) μ)
    (hK : ∀ z > 0, K z/z = r + clampedReal μ z)
    (hF : Tendsto (fun z => K z/z) (𝓝[>] (0:ℝ)) (𝓝 F)) :
    μ univ = ENNReal.ofReal (F-r) ∧ μ.real univ = F-r := by
  let δ (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hδpos (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδmono : Antitone δ := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hδ : Tendsto δ atTop (𝓝[>] (0:ℝ)) := by
    rw [nhdsWithin, tendsto_inf]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      tendsto_principal.mpr (.of_forall hδpos)⟩
  have hlim : Tendsto (clampedReal μ) (𝓝[>] (0:ℝ)) (𝓝 (F-r)) := by
    apply (hF.sub tendsto_const_nhds).congr'
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with z hz
    rw [hK z (mem_Ioi.mp hz)]
    ring
  have hM : Tendsto (fun j => ∫⁻ y : ℝ, ENNReal.ofReal (y/(y+δ j)) ∂μ) atTop
      (𝓝 (μ univ)) := by
    have h := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
      (f := fun j y => ENNReal.ofReal (y/(y+δ j))) (F := fun _ => 1)
      (fun j => (hfinite _ (hδpos j)).aemeasurable.ennreal_ofReal) ?_ ?_
    · simpa using h
    · filter_upwards [hμ] with y hy i j hij
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hy.le (by positivity)
        (show y+δ j ≤ y+δ i by linarith only [hδmono hij]))
    · filter_upwards [hμ] with y hy
      have ht := tendsto_const_nhds (x := y).div
        (tendsto_const_nhds.add (hδ.mono_right nhdsWithin_le_nhds)) (by simpa using hy.ne')
      have ht' : Tendsto (fun n : ℕ => y/(y+δ n)) atTop (𝓝 1) := by
        have hone : y/(y+0) = 1 := by simp [hy.ne']
        rw [← hone]
        exact ht
      have hOf := (ENNReal.continuous_ofReal.tendsto (1:ℝ)).comp ht'
      change Tendsto (fun n : ℕ => ENNReal.ofReal (y/(y+δ n))) atTop (𝓝 (ENNReal.ofReal 1)) at hOf
      rwa [ENNReal.ofReal_one] at hOf
  have hL : Tendsto (fun j => ∫⁻ y : ℝ, ENNReal.ofReal (y/(y+δ j)) ∂μ) atTop
      (𝓝 (ENNReal.ofReal (F-r))) := by
    apply ((ENNReal.continuous_ofReal.tendsto _).comp (hlim.comp hδ)).congr
    intro j
    exact ofReal_integral_eq_lintegral_ofReal (hfinite _ (hδpos j))
      (hμ.mono fun y hy => by
        exact div_nonneg hy.le (add_nonneg hy.le (hδpos j).le))
  have heq := tendsto_nhds_unique hM hL
  exact ⟨heq, by rw [MeasureTheory.measureReal_def, heq, ENNReal.toReal_ofReal (sub_nonneg.mpr hr)]⟩

/-- Actual absolutely continuous inverse measure of the measured cut. -/
noncomputable def inverseWeight (ρ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ρ s/(2*Real.pi*s^2)

noncomputable def densityMeasure (w : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun s => ENNReal.ofReal (w s))

/-- Euclidean restriction of the same released Stieltjes law used for the
timelike discontinuity; the real experiment and virtual exchange use the
same measure but different evaluations. -/
theorem stieltjes_positive_axis (w : ℝ → ℝ) (hw : Measurable w)
    (hn : ∀ y, 0 ≤ w y) (z : ℝ) :
    (Boundary.stieltjes w (-z) 0).re = moment (densityMeasure w) 0 z := by
  rw [← Boundary.stieltjes_withDensity w (-z) 0 hw hn]
  unfold moment densityMeasure
  simp only [kernel_zero_index]
  have he : (fun y : ℝ => (Boundary.denominator (-z) 0 y)⁻¹) =
      (fun y : ℝ => (((y+z)⁻¹:ℝ):ℂ)) := by
    funext y
    simp [Boundary.denominator, sub_neg_eq_add]
  rw [he, integral_complex_ofReal, Complex.ofReal_re]

/-- The interacting spectral-weight sum rule in source §35, in its
literal density normalization. The signed optical quantity `ρ` must
itself be the nonnegative inverse spectral cut in the assumed representation. -/
theorem saturated_cut_integral (ρ K : ℝ → ℝ) (F : ℝ) (hF₀ : 0 ≤ F)
    (hρm : Measurable ρ) (hρ : ∀ y, 0 ≤ ρ y) (hzero : ∀ y ≤ 0, ρ y = 0)
    (hfinite : ∀ z > 0, Integrable (fun y : ℝ => y/(y+z)) (densityMeasure (inverseWeight ρ)))
    (hK : ∀ z > 0, K z/z = clampedReal (densityMeasure (inverseWeight ρ)) z)
    (hF : Tendsto (fun z => K z/z) (𝓝[>] (0:ℝ)) (𝓝 F)) :
    Integrable (inverseWeight ρ) ∧ (∫ s in Ioi (0:ℝ), inverseWeight ρ s) = F := by
  let w := inverseWeight ρ
  have hw₀ (y : ℝ) : 0 ≤ w y := div_nonneg (hρ y) (by positivity)
  have hws (y : ℝ) (hy : y ≤ 0) : w y = 0 := by simp [w, inverseWeight, hzero y hy]
  have hμ : ∀ᵐ y ∂(densityMeasure w), 0 < y := by
    rw [ae_iff]
    rw [show {y : ℝ | ¬ 0 < y} = Iic 0 by ext y; simp]
    rw [densityMeasure, withDensity_apply _ measurableSet_Iic]
    have hz : (fun s => ENNReal.ofReal (w s)) =ᵐ[volume.restrict (Iic 0)]
        (fun _ => 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      simp [hws y hy]
    rw [lintegral_congr_ae hz, lintegral_zero]
  have hm := (inverse_spectral_mass (densityMeasure w) K 0 F hμ hF₀
    hfinite (by simpa only [zero_add] using hK) hF).1
  have hl : (∫⁻ s, ENNReal.ofReal (w s)) = ENNReal.ofReal F := by
    simpa only [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      sub_zero] using hm
  have hwAE : 0 ≤ᵐ[volume] w := ae_of_all _ hw₀
  have hwInt : Integrable w := by
    refine ⟨?_, ?_⟩
    · apply Measurable.aestronglyMeasurable
      unfold w inverseWeight
      fun_prop
    · rw [hasFiniteIntegral_iff_ofReal hwAE, hl]
      exact ENNReal.ofReal_lt_top
  refine ⟨hwInt, ?_⟩
  have hwTot : (∫ s, w s) = F := by
    rw [integral_eq_lintegral_of_nonneg_ae hwAE hwInt.1, hl, ENNReal.toReal_ofReal hF₀]
  have hi : (Ioi (0:ℝ)).indicator w =ᵐ[volume] w := by
    filter_upwards with y
    by_cases hy : 0 < y
    · simp [hy]
    · simp [hy, hws y (not_lt.mp hy)]
  rw [← integral_indicator measurableSet_Ioi, integral_congr_ae hi]
  exact hwTot

/-- Positive weight cannot be added to an already saturated inverse
spectrum while preserving its total mass and zero inverse fraction. -/
theorem no_additive_cut (μ ν : Measure ℝ) (F : ℝ)
    (hm : μ univ = ENNReal.ofReal F) (hplus : (μ+ν) univ = ENNReal.ofReal F) :
    ν = 0 := by
  change μ univ + ν univ = ENNReal.ofReal F at hplus
  rw [hm] at hplus
  apply Measure.measure_univ_eq_zero.mp
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hplus.trans (add_zero _).symm)

/-- A gapless cut admits a finite inertia contribution in this window
but not the next inverse moment when its normalized weight is bounded
above and bounded below away from zero. This is not a new gapped
pair threshold, nor an assertion that any particular full cut has this law. -/
theorem gapless_window (w : ℝ → ℝ) (b c C : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hw : Measurable w) (hbnd : ∀ y ∈ Ioo 0 b, c ≤ w y ∧ w y ≤ C) :
    IntegrableOn w (Ioo 0 b) ∧ ¬ IntegrableOn (fun y => w y/y) (Ioo 0 b) := by
  have hconst : IntegrableOn (fun _ : ℝ => C) (Ioo 0 b) :=
    integrableOn_const (by simp)
  refine ⟨hconst.mono' hw.aestronglyMeasurable ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (hc.le.trans (hbnd y hy).1)]
    exact (hbnd y hy).2
  · intro hi
    have hcInv : IntegrableOn (fun y : ℝ => c*y⁻¹) (Ioo 0 b) := by
      apply hi.mono' ((measurable_const.mul measurable_inv).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      change ‖c*y⁻¹‖ ≤ w y/y
      rw [Real.norm_of_nonneg (mul_nonneg hc.le (inv_nonneg.mpr hy.1.le)), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hbnd y hy).1 hy.1.le
    have hinv := hcInv.const_mul c⁻¹
    have he (y : ℝ) : c⁻¹ * (c*y⁻¹) = y⁻¹ := by
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    simp_rw [he, ← Real.rpow_neg_one] at hinv
    linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff hb).mp hinv]

#print axioms massless_residue
#print axioms inverse_moments_from_measured_response
#print axioms inverse_spectral_mass
#print axioms stieltjes_positive_axis
#print axioms saturated_cut_integral
#print axioms no_additive_cut
#print axioms gapless_window

/-- The real cut-off next inverse moment is literally squeezed between
two logarithms, not merely assigned a divergent formal Taylor coefficient. -/
theorem gapless_cutoff_log_bounds (w : ℝ → ℝ) (b c C l u : ℝ)
    (hl : 0 < l) (hlu : l < u) (hu : u < b) (hc : 0 < c) (hw : Measurable w)
    (hbnd : ∀ y ∈ Ioo 0 b, c ≤ w y ∧ w y ≤ C) :
    c * Real.log (u/l) ≤ (∫ y in l..u, w y/y) ∧
    (∫ y in l..u, w y/y) ≤ C * Real.log (u/l) := by
  have hC : 0 ≤ C := hc.le.trans ((hbnd l ⟨hl, hlu.trans hu⟩).1.trans
    (hbnd l ⟨hl, hlu.trans hu⟩).2)
  have hi : IntervalIntegrable (fun y => w y/y) volume l u := by
    rw [intervalIntegrable_iff, uIoc_of_le hlu.le]
    apply (integrableOn_const (C := C/l) (by simp)).mono'
      ((hw.div measurable_id).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hp := hl.trans hy.1
    have hwy := hbnd y ⟨hp, hy.2.trans_lt hu⟩
    change ‖w y/y‖ ≤ C/l
    rw [Real.norm_of_nonneg (div_nonneg (hc.le.trans hwy.1) hp.le)]
    exact (div_le_div_of_nonneg_right hwy.2 hp.le).trans
      (div_le_div_of_nonneg_left hC hl hy.1.le)
  have hj : IntervalIntegrable (fun y : ℝ => y⁻¹) volume l u := by
    refine (continuousOn_id.inv₀ ?_).intervalIntegrable
    intro y hy
    rw [uIcc_of_le hlu.le] at hy
    exact (hl.trans_le hy.1).ne'
  have hlow := intervalIntegral.integral_mono_on hlu.le (hj.const_mul c) hi (fun y hy => by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hbnd y ⟨hl.trans_le hy.1, hy.2.trans_lt hu⟩).1
      (hl.le.trans hy.1))
  have hhigh := intervalIntegral.integral_mono_on hlu.le hi (hj.const_mul C) (fun y hy => by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hbnd y ⟨hl.trans_le hy.1, hy.2.trans_lt hu⟩).2
      (hl.le.trans hy.1))
  exact ⟨by simpa only [intervalIntegral.integral_const_mul, integral_inv_of_pos hl (hl.trans hlu)] using hlow,
    by simpa only [intervalIntegral.integral_const_mul, integral_inv_of_pos hl (hl.trans hlu)] using hhigh⟩

/-- Formulation starting with the actual massless propagator residue,
rather than taking the inverse slope as an independent datum. -/
theorem inverse_slope_of_residue (K : ℝ → ℝ) (F : ℝ) (hF₀ : 0 < F)
    (hD : Tendsto (fun z : ℝ => z*(K z)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 F⁻¹)) :
    Tendsto (fun z : ℝ => K z/z) (𝓝[>] (0:ℝ)) (𝓝 F) := by
  simpa only [mul_inv_rev, inv_inv, div_eq_mul_inv] using hD.inv₀ (inv_ne_zero hF₀.ne')

#print axioms gapless_cutoff_log_bounds
#print axioms inverse_slope_of_residue

end SAQG.Release.InverseMoments
