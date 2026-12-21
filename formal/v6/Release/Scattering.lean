import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Part V scattering, cut normalization and positivity. The input K is the
same material inverse from rev:H, evaluated on the lower lip. No cycle in
the proof computes a new spectral measure from the same observable. -/
namespace SAQG.Release.Scattering
open Complex Set Filter MeasureTheory
open scoped Topology Interval

/-- rev:inverse: convert the signed lower-lip imaginary part into the density
of the reciprocal (n = Im D/π). The boundary limit of D = 1/K is given; this
calculation checks the inversion signs and normalization. -/
theorem released_density (K : ℂ) (ρ : ℝ) (hlip : ρ = -2*K.im) :
    (K⁻¹).im / Real.pi = ρ / ((2*Real.pi) * Complex.normSq K) := by
  rw [Complex.inv_im, hlip]
  by_cases hK : Complex.normSq K = 0
  · simp [hK]
  · field_simp [Real.pi_ne_zero, hK]

/-- rev:drive: the 3 in a three-displacement ansatz is fixed by the
normalization of the shear force. This is a choice of vertex; not a
consequence inferred from the inverse function alone. -/
theorem drive_cube (H z : ℂ) (hz : z ≠ 0) :
    let U := (1-H)/z
    let L := -3*U^3
    1+z^3*L/3 = 1-(1-H)^3 := by
  dsimp
  field_simp [hz]
  ring

/-- rev:elastic. Optical absorption for one specified channel is
nonnegative because the physical coupling is squared, not its signed sum. -/
theorem absorption_nonnegative (F s g n : ℝ) (hn : 0 ≤ n) :
    0 ≤ Real.pi*s^6/(12*F^2)*g^2*n := by positivity

/-- The unitarity disk gives a real-part bound independently of the sign
and size of the imaginary part. -/
theorem disk_real_bound (a : ℂ) (h : ‖1 + 2 * I * a‖ ≤ 1) :
    |a.re| ≤ 1/2 := by
  have hdisk : Complex.normSq (1+2*I*a) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)
  rw [Complex.normSq_apply] at hdisk
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hdisk
  norm_num at hdisk
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (1-2*a.im), sq_nonneg (a.re+1/2), sq_nonneg (a.re-1/2)]

/-- rev:growth. An exact negative fifth-power asymptotic is incompatible
with eventual membership in the unitary disk. The principal-value limit
is a genuine hypothesis to this implication. -/
theorem growth_exits_disk (a : ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun s : ℝ => (a s).re/s^5) atTop (𝓝 (-c))) :
    ∀ᶠ s in atTop, ¬ ‖1+2*I*a s‖ ≤ 1 := by
  have hratio : ∀ᶠ s : ℝ in atTop, (a s).re/s^5 < -c/2 :=
    h.eventually (gt_mem_nhds (show -c < -c/2 by linarith))
  filter_upwards [hratio, eventually_ge_atTop (1 + 1/c)] with s hr hs hd
  have hs1 : 1 ≤ s := by linarith [one_div_pos.mpr hc]
  have hs0 : 0 < s := by linarith
  have hp : s ≤ s^5 := by
    calc s = s^1 := (pow_one s).symm
         _ ≤ s^5 := pow_le_pow_right₀ hs1 (by norm_num)
  have hc1 : 1 < c*s := by
    have hs' : 1/c < s := by linarith
    have := (div_lt_iff₀ hc).1 hs'
    simpa [mul_comm] using this
  have hc5 : 1 < c*s^5 := hc1.trans_le (mul_le_mul_of_nonneg_left hp hc.le)
  have hbad := (div_lt_iff₀ (pow_pos hs0 5)).1 hr
  have hdisk := (abs_le.mp (disk_real_bound (a s) hd)).1
  nlinarith

/-- The central interval contributes strictly positive optical weight. The
diagonal identical-pair measure and external tree normalization are those
of rev:optical; the proof does not require the closed-form antiderivative or
take the removed forward-regulator limit. -/
noncomputable def centralTreeDensity (s F x : ℝ) : ℝ :=
  (2*s/(F*(1-x^2)))^2/(32*Real.pi)

theorem central_optical_positive (s F b : ℝ) (hs : 0 < s) (hF : 0 < F)
    (hb : 0 < b) (hb1 : b < 1) :
    0 < ∫ x in -b..b, centralTreeDensity s F x := by
  have hsI : -b ≤ b := by linarith
  have hx (x : ℝ) (hx : x ∈ Icc (-b) b) : 0 < 1-x^2 := by
    have h₁ : x < 1 := hx.2.trans_lt hb1
    have h₂ : -1 < x := (show -1 < -b by linarith).trans_le hx.1
    nlinarith [(mul_pos (show 0 < 1-x by linarith) (show 0 < 1+x by linarith))]
  have hcont : ContinuousOn (centralTreeDensity s F) (Icc (-b) b) := by
    have hc₁ : ContinuousOn (fun x : ℝ => F*(1-x^2)) (Icc (-b) b) := by fun_prop
    have hc₂ : ContinuousOn (fun x : ℝ => 2*s/(F*(1-x^2))) (Icc (-b) b) :=
      continuousOn_const.div hc₁ (fun x h => (mul_pos hF (hx x h)).ne')
    exact (hc₂.pow 2).div_const _
  have hpos (x : ℝ) (hj : x ∈ Icc (-b) b) : 0 < centralTreeDensity s F x := by
    unfold centralTreeDensity
    exact div_pos (pow_pos (div_pos (mul_pos (by norm_num) hs) (mul_pos hF (hx x hj))) _)
      (mul_pos (by norm_num) Real.pi_pos)
  rw [intervalIntegral.integral_of_le hsI]
  have hm : IntegrableOn (centralTreeDensity s F) (Ioc (-b) b) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hp : 0 ≤ᵐ[volume.restrict (Ioc (-b) b)] centralTreeDensity s F :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall
      fun x hx => (hpos x (Ioc_subset_Icc_self hx)).le)
  exact (integral_pos_iff_support_of_nonneg_ae hp hm).2 (by
    have hsub : Ioc (-b) b ⊆ Function.support (centralTreeDensity s F) :=
      fun x hx => (hpos x (Ioc_subset_Icc_self hx)).ne'
    have hmon := measure_mono (μ := volume.restrict (Ioc (-b) b)) hsub
    have hlen : 0 < volume (Ioc (-b) b) := by
      rw [Real.volume_Ioc, ENNReal.ofReal_pos]
      linarith
    refine (show 0 < volume.restrict (Ioc (-b) b) (Ioc (-b) b) by
      rw [Measure.restrict_apply measurableSet_Ioc, inter_self]
      exact hlen).trans_le hmon)

#print axioms released_density
#print axioms drive_cube
#print axioms absorption_nonnegative
#print axioms disk_real_bound
#print axioms growth_exits_disk
#print axioms central_optical_positive
end SAQG.Release.Scattering
