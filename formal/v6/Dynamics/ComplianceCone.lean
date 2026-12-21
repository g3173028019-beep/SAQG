import Dynamics.StaticGuide
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv

/-! §20 equal-strength comparison: real moments of a fixed, positive
proper-load measure. This file proves the strict logarithmic curvature
needed by the translated compliance comparison. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace SAQG.Full.Dynamics.ComplianceCone

private theorem loadPower_integrable {α : Type*} {m : MeasurableSpace α}
    (μ : Measure α) [IsFiniteMeasure μ] (C : α → ℝ) (hC : Measurable C)
    (hC₀ : ∀ᵐ q ∂μ, 0 ≤ C q) (x : ℝ) (hx : 0 < x) (n : ℕ) :
    Integrable (fun q => ((x+C q)^n)⁻¹) μ := by
  refine (integrable_const ((x^n)⁻¹)).mono'
    (show Measurable (fun q => ((x+C q)^n)⁻¹) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [hC₀] with q hq
  have h1 : x ≤ x+C q := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hx.le h1 n)

private theorem loadPower_hasDeriv {α : Type*} {m : MeasurableSpace α}
    (μ : Measure α) [IsFiniteMeasure μ] (C : α → ℝ) (hC : Measurable C)
    (hC₀ : ∀ᵐ q ∂μ, 0 ≤ C q) (x : ℝ) (hx : 0 < x) (n : ℕ) :
    HasDerivAt (fun t : ℝ => ∫ q, ((t+C q)^(n+1))⁻¹ ∂μ)
      (-((n+1:ℕ):ℝ) * ∫ q, ((x+C q)^(n+2))⁻¹ ∂μ) x := by
  let G := fun (t : ℝ) (q : α) => -((n+1:ℕ):ℝ) * ((t+C q)^(n+2))⁻¹
  have hg (t : ℝ) : AEStronglyMeasurable (G t) μ :=
    (show Measurable (G t) by unfold G; fun_prop).aestronglyMeasurable
  have hb (q : α) (hq : 0 ≤ C q) (t : ℝ) (ht : t ∈ Ioi (x/2)) :
      ‖G t q‖ ≤ ((n+1:ℕ):ℝ) * ((x/2)^(n+2))⁻¹ := by
    have hh : 0 < x/2 := by positivity
    have H : 0 < t+C q := by linarith [show x/2<t from ht]
    have H' : x/2 ≤ t+C q := by linarith [show x/2<t from ht]
    rw [show ‖G t q‖ = ((n+1:ℕ):ℝ) * ((t+C q)^(n+2))⁻¹ by
      unfold G
      rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ ((n+1:ℕ):ℝ)),
          abs_of_nonneg (by positivity : 0 ≤ ((t+C q)^(n+2))⁻¹)]]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hh.le H' _)) (by positivity)
  have hpoint (q : α) (hq : 0 ≤ C q) (t : ℝ) (ht : t ∈ Ioi (x/2)) :
      HasDerivAt (fun u : ℝ => ((u+C q)^(n+1))⁻¹) (G t q) t := by
    have h : 0 < t+C q := by linarith [show x/2<t from ht]
    have H := (((hasDerivAt_id t).add_const (C q)).pow (n+1)).inv (pow_ne_zero _ h.ne')
    convert H using 1
    · rfl
    · simp only [id_eq, Nat.add_sub_cancel, mul_one]
      change -((n+1:ℕ):ℝ) * ((t+C q)^(n+2))⁻¹ =
        -(↑(n+1) * (t+C q)^n) / ((t+C q)^(n+1))^2
      rw [show n+2 = (n+1)+1 by omega, pow_succ, pow_succ, pow_two]
      field_simp [h.ne',pow_ne_zero _ h.ne']
      <;> ring
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun (t : ℝ) (q : α) => ((t+C q)^(n+1))⁻¹)
    (s := Ioi (x/2)) (bound := fun _ => ((n+1:ℕ):ℝ) * ((x/2)^(n+2))⁻¹)
    (Ioi_mem_nhds (by linarith : x/2<x))
    (Eventually.of_forall (fun t => (show Measurable (fun q => ((t+C q)^(n+1))⁻¹) by fun_prop).aestronglyMeasurable))
    (loadPower_integrable μ C hC hC₀ x hx _) (F' := G) (hg x)
    (hC₀.mono hb) (integrable_const _) (hC₀.mono hpoint)).2
  simpa only [G,integral_const_mul] using H

 
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (C : α → ℝ) (hC : Measurable C) (hC₀ : ∀ᵐ q ∂μ, 0 ≤ C q)

def moment (x : ℝ) (n : ℕ) : ℝ := ∫ q, ((x+C q)^n)⁻¹ ∂μ

include hC hC₀ in
theorem moment_hasDeriv (x : ℝ) (hx : 0 < x) (n : ℕ) :
    HasDerivAt (fun y => moment μ C y (n+1))
      (-((n+1:ℕ):ℝ)*moment μ C x (n+2)) x :=
  loadPower_hasDeriv μ C hC hC₀ x hx n

include hC hC₀ in
theorem moment_pos (hμ : μ ≠ 0) (x : ℝ) (hx : 0 < x) (n : ℕ) :
    0 < moment μ C x n := by
  have hI := loadPower_integrable μ C hC hC₀ x hx n
  have hPos : ∀ᵐ q ∂μ, 0 < ((x+C q)^n)⁻¹ := hC₀.mono (fun q hq => by
    have Hq : 0 < x+C q := by linarith
    exact inv_pos.mpr (pow_pos Hq _))
  have hS : Function.support (fun q => ((x+C q)^n)⁻¹) =ᵐ[μ] univ := by
    filter_upwards [hPos] with q h
    exact iff_true_intro h.ne'
  unfold moment
  rw [integral_pos_iff_support_of_nonneg_ae (hPos.mono (fun _ h => h.le)) hI,measure_congr hS]
  exact Measure.measure_univ_pos.2 hμ

include hC hC₀ in
theorem moment_log_convex_discrete (hμ : μ ≠ 0) (x : ℝ) (hx : 0 < x) (n : ℕ) :
    moment μ C x (n+1)^2 ≤ moment μ C x n * moment μ C x (n+2) := by
  let m₀ := moment μ C x n
  let m₁ := moment μ C x (n+1)
  let m₂ := moment μ C x (n+2)
  let k := m₁/m₀
  have hn := moment_pos μ C hC hC₀ hμ x hx n
  have h₀ := loadPower_integrable μ C hC hC₀ x hx n
  have h₁ := loadPower_integrable μ C hC hC₀ x hx (n+1)
  have h₂ := loadPower_integrable μ C hC hC₀ x hx (n+2)
  have hI : 0 ≤ ∫ q, ((x+C q)^(n+2))⁻¹ - (2*k)*((x+C q)^(n+1))⁻¹ +
      k^2*((x+C q)^n)⁻¹ ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hC₀] with q hq
    have h : 0 < x+C q := by linarith
    have e : ((x+C q)^(n+2))⁻¹ - (2*k)*((x+C q)^(n+1))⁻¹ +
        k^2*((x+C q)^n)⁻¹ = ((x+C q)^n)⁻¹*((x+C q)⁻¹-k)^2 := by
      rw [show n+2=(n+1)+1 by omega,pow_succ,pow_succ]
      field_simp [h.ne',pow_ne_zero _ h.ne']
      <;> ring
    rw [e]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg h.le _)) (sq_nonneg _)
  have ha := integral_add (h₂.sub (h₁.const_mul (2*k))) (h₀.const_mul (k^2))
  have hb := integral_sub h₂ (h₁.const_mul (2*k))
  simp only [Pi.add_apply,Pi.sub_apply] at ha hb
  rw [ha,hb,integral_const_mul,integral_const_mul] at hI
  change 0 ≤ m₂-(2*k)*m₁+k^2*m₀ at hI
  have hm₀ : 0 < m₀ := hn
  have H := mul_nonneg hm₀.le hI
  have E : m₀*(m₂-(2*k)*m₁+k^2*m₀) = m₀*m₂-m₁^2 := by
    unfold k
    field_simp [hm₀.ne']
    <;> ring
  rw [E] at H
  exact sub_nonneg.mp H

private def logSlope (x : ℝ) (n : ℕ) :=
  -((n+1:ℕ):ℝ)*moment μ C x (n+2)/moment μ C x (n+1)

include hC hC₀ in
theorem logSlope_hasDeriv_pos (hμ : μ ≠ 0) (x : ℝ) (hx : 0 < x) (n : ℕ) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun y => logSlope μ C y n) d x := by
  let A := moment μ C x (n+1)
  let B := moment μ C x (n+2)
  let D := moment μ C x (n+3)
  let r := ((n+1:ℕ):ℝ)
  have hA : 0 < A := moment_pos μ C hC hC₀ hμ x hx _
  have hD : 0 < D := moment_pos μ C hC hC₀ hμ x hx _
  have hr : 0 < r := by unfold r; positivity
  have hCS : B^2 ≤ A*D := moment_log_convex_discrete μ C hC hC₀ hμ x hx (n+1)
  have HB := moment_hasDeriv μ C hC hC₀ x hx (n+1)
  have HA := moment_hasDeriv μ C hC hC₀ x hx n
  have HT := (HB.const_mul (-r)).div HA hA.ne'
  refine ⟨r*((r+1)*A*D-r*B^2)/A^2,?_,?_⟩
  · have H := mul_nonneg hr.le (sub_nonneg.mpr hCS)
    have Hp := mul_pos hA hD
    exact div_pos (mul_pos hr (by nlinarith)) (sq_pos_of_ne_zero hA.ne')
  · change HasDerivAt (fun y => logSlope μ C y n)
        ((-r*(-((n+1+1:ℕ):ℝ)*D)*A-(-r)*B*((-r)*B))/A^2) x at HT
    rw [show ((n+1+1:ℕ):ℝ) = r+1 by unfold r; push_cast; rfl] at HT
    convert HT using 1 <;> ring

include hC hC₀ in
theorem compliance_log_strictConvex (hμ : μ ≠ 0) (n : ℕ) :
    StrictConvexOn ℝ (Ioi 0) (fun x => Real.log (moment μ C x (n+1))) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi (0:ℝ))
  · intro x hx
    have H := (moment_hasDeriv μ C hC hC₀ x hx n).log
      (moment_pos μ C hC hC₀ hμ x hx _).ne'
    exact H.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨d,hd,Hd⟩ := logSlope_hasDeriv_pos μ C hC hC₀ hμ x hx n
    have hm : ∀ᶠ y in 𝓝 x, deriv (fun t => Real.log (moment μ C t (n+1))) y = logSlope μ C y n := by
      filter_upwards [Ioi_mem_nhds (show 0<x from hx)] with y hy
      exact ((moment_hasDeriv μ C hC hC₀ y hy n).log
        (moment_pos μ C hC hC₀ hμ y hy _).ne').deriv
    change 0 < deriv (deriv (fun x => Real.log (moment μ C x (n+1)))) x
    rw [(Hd.congr_of_eventuallyEq hm).deriv]
    exact hd

#print axioms moment_log_convex_discrete
#print axioms compliance_log_strictConvex

end SAQG.Full.Dynamics.ComplianceCone
