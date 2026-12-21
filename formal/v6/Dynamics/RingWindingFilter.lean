import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Exact source §23 finite-circle winding cancellation for a genuine
integer harmonic. No shift of a discrete momentum sum is assumed. -/
noncomputable section
open MeasureTheory Set intervalIntegral
namespace SAQG.Full.Dynamics

private def expCosPrimitive (D B u : ℝ) :=
  Real.exp (D*u) * (D*Real.cos (B*u)+B*Real.sin (B*u))

private theorem expCosPrimitive_deriv (D B u : ℝ) :
    HasDerivAt (expCosPrimitive D B)
      ((D^2+B^2)*(Real.exp (D*u)*Real.cos (B*u))) u := by
  have hd : HasDerivAt (fun t : ℝ => D*t) D u := by
    simpa [id,one_mul,mul_one] using (hasDerivAt_id u).const_mul D
  have hb : HasDerivAt (fun t : ℝ => B*t) B u := by
    simpa [id,one_mul,mul_one] using (hasDerivAt_id u).const_mul B
  have H := hd.exp.mul ((hb.cos.const_mul D).add (hb.sin.const_mul B))
  convert H using 1
  · rfl
  · simp only [Pi.add_apply]; ring

theorem integer_winding_exponential_filter (D : ℝ) (n : ℤ) :
    (D^2+((n:ℝ)*(2*Real.pi))^2)*
      (∫ u in (0:ℝ)..1,Real.exp (D*u)*Real.cos ((n:ℝ)*(2*Real.pi)*u)) =
    D^2*(∫ u in (0:ℝ)..1,Real.exp (D*u)) := by
  let B : ℝ := (n:ℝ)*(2*Real.pi)
  have hc : Real.cos B=1 := by simp [B,Real.cos_int_mul_two_pi]
  have hs : Real.sin B=0 := by simpa [B] using Real.sin_add_int_mul_two_pi 0 n
  have hf : Continuous (fun u : ℝ => (D^2+B^2)*(Real.exp (D*u)*Real.cos (B*u))) := by fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => expCosPrimitive_deriv D B u) (hf.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hI
  have hf₂ : Continuous (fun u : ℝ => D*Real.exp (D*u)) := by fun_prop
  have hE (u : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (D*t)) (D*Real.exp (D*u)) u := by
    have h : HasDerivAt (fun t : ℝ => D*t) D u := by
      simpa [id,one_mul,mul_one] using (hasDerivAt_id u).const_mul D
    simpa only [mul_comm] using h.exp
  have hJ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hE u)
    (hf₂.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hJ
  simp only [expCosPrimitive,mul_one,mul_zero,Real.exp_zero,Real.cos_zero,Real.sin_zero,
    hc,hs,add_zero,one_mul] at hI hJ
  change (D^2+B^2)*(∫ u in (0:ℝ)..1,Real.exp (D*u)*Real.cos (B*u)) =
    D^2*(∫ u in (0:ℝ)..1,Real.exp (D*u))
  rw [hI,show D^2*(∫ u in (0:ℝ)..1,Real.exp (D*u)) =
    D*(D*(∫ u in (0:ℝ)..1,Real.exp (D*u))) by ring,hJ]
  ring

def mixedWindingMass (y₀ y₁ u : ℝ) := u*y₁+(1-u)*y₀

theorem actual_winding_mass_filter (y₀ y₁ t : ℝ) (n : ℤ) (hn : n≠0) :
    let D := t*(y₁-y₀)
    let B := (n:ℝ)*(2*Real.pi)
    (∫ u in (0:ℝ)..1,Real.exp (-t*mixedWindingMass y₀ y₁ u)*Real.cos (B*u)) =
      (D^2/(D^2+B^2))*(∫ u in (0:ℝ)..1,Real.exp (-t*mixedWindingMass y₀ y₁ u)) := by
  intro D B
  have hB : B≠0 := mul_ne_zero (by exact_mod_cast hn) (by positivity)
  have hden : 0<D^2+B^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hB)
  have e (u : ℝ) : Real.exp (-t*mixedWindingMass y₀ y₁ u) =
      Real.exp (-t*y₀)*Real.exp ((-D)*u) := by
    rw [← Real.exp_add]
    congr 1
    unfold mixedWindingMass D
    ring
  simp_rw [e, mul_assoc (Real.exp (-t*y₀)),intervalIntegral.integral_const_mul]
  have H := integer_winding_exponential_filter (-D) n
  change ((-D)^2+B^2)*(∫ u in (0:ℝ)..1,Real.exp (-D*u)*Real.cos (B*u)) =
      (-D)^2*(∫ u in (0:ℝ)..1,Real.exp (-D*u)) at H
  rw [neg_sq] at H
  have eI : (∫ u in (0:ℝ)..1,Real.exp (-D*u)*Real.cos (B*u)) =
      D^2/(D^2+B^2)*(∫ u in (0:ℝ)..1,Real.exp (-D*u)) := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hden.ne').2
    simpa only [mul_comm,div_mul_eq_mul_div] using H
  rw [eI]
  ring

#print axioms integer_winding_exponential_filter
#print axioms actual_winding_mass_filter
end SAQG.Full.Dynamics
