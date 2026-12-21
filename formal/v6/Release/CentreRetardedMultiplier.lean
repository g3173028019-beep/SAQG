import Release.CentreFibreMeasure
import Release.ScalarRetardedOscillator
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-! Bounded retarded sine multiplier on the same compact resolvent and its
exact scalar spectral integral. The vanishing reciprocal endpoint is
handled by an explicit uniform bound, not a mass cutoff postulate. -/
namespace SAQG.Release.CentreRetardedMultiplier
open MeasureTheory Filter Set
open SAQG.Release.ScalarRetardedOscillator SAQG.Release.CentreFibreMeasure
open scoped Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000

def compactSine (p t r : ℝ) : ℝ :=
  if 0 < r then retarded p (r⁻¹ - 1) t else 0

theorem compactSine_small (p t r : ℝ) (hr : 0<r) (hh : r≤1/2) :
    |compactSine p t r| ≤ Real.sqrt (2*r) := by
  have hri : 1 ≤ 1/(2*r) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hd : 1/(2*r) ≤ p^2 + (r⁻¹-1) := by
    have he : r⁻¹ = 2*(1/(2*r)) := by field_simp
    rw [he]
    linarith [sq_nonneg p]
  have hd' : 0 < p^2+(r⁻¹-1) := (zero_lt_one.trans_le hri).trans_le hd
  have hw : 0 < Real.sqrt (p^2+(r⁻¹-1)) := Real.sqrt_pos.2 hd'
  have hinv : (Real.sqrt (p^2+(r⁻¹-1)))⁻¹ ≤ Real.sqrt (2*r) := by
    calc
      _ ≤ (Real.sqrt (1/(2*r)))⁻¹ :=
        (inv_le_inv₀ hw (Real.sqrt_pos.2 (by positivity))).2 (Real.sqrt_le_sqrt hd)
      _ = _ := by rw [one_div, Real.sqrt_inv, inv_inv]
  rw [compactSine, ite_eq_left hr, retarded,sine_eq_div hw.ne',abs_div,abs_of_pos hw]
  exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hw.le).trans
    (by simpa only [one_div] using hinv)

theorem compactSine_continuous (p t : ℝ) : Continuous (compactSine p t) := by
  apply continuous_iff_continuousAt.2
  intro r
  rcases lt_trichotomy r 0 with hn | rfl | hp
  · have hc : ContinuousAt (fun _ : ℝ => (0:ℝ)) r := continuousAt_const
    apply hc.congr
    filter_upwards [gt_mem_nhds hn] with y hy
    simp [compactSine,not_lt_of_ge (le_of_lt hy)]
  · have he : compactSine p t 0 = 0 := by simp [compactSine]
    show Tendsto (compactSine p t) (𝓝 0) (𝓝 (compactSine p t 0))
    rw [he]
    apply squeeze_zero_norm' (a := fun y : ℝ => Real.sqrt (2*y))
    · filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)] with y hy
      by_cases h : 0 < y
      · simpa only [Real.norm_eq_abs] using compactSine_small p t y h hy.le
      · simp [compactSine,h]
    · have hc : Continuous (fun y : ℝ => Real.sqrt (2*y)) := by fun_prop
      have h : Tendsto (fun y : ℝ => Real.sqrt (2*y)) (𝓝 0) (𝓝 (Real.sqrt (2*0))) :=
        hc.continuousAt
      simpa only [mul_zero,Real.sqrt_zero] using h
  · have h : ContinuousAt (fun y : ℝ => (p,y⁻¹-1,t)) r := by
      fun_prop (disch := exact hp.ne')
    apply (retarded_joint_continuous.continuousAt.comp h).congr
    filter_upwards [lt_mem_nhds hp] with y hy
    simp [compactSine,hy]

theorem compactSine_bound (p t r : ℝ) : ‖compactSine p t r‖ ≤ max t 0 := by
  by_cases h : 0<r
  · simpa [compactSine,h] using retarded_uniform p (r⁻¹-1) t
  · simp [compactSine,h]

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def centreRetarded (R : H →L[ℂ] H) (p t : ℝ) : H →L[ℂ] H :=
  cfc (compactSine p t) R

theorem centreRetarded_norm (R : H →L[ℂ] H) (p t : ℝ) :
    ‖centreRetarded R p t‖ ≤ max t 0 :=
  norm_cfc_le (le_max_right t 0) (fun r _ => compactSine_bound p t r)

theorem centreRetarded_spectral (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (p t : ℝ) (u : H) :
    (inner ℂ u (centreRetarded R p t u)).re =
      ∫ r : spectrum ℝ R, compactSine p t r ∂vectorMeasure R hR u := by
  let f := ContinuousMap.restrict (spectrum ℝ R)
    (⟨compactSine p t,compactSine_continuous p t⟩ : C(ℝ,ℝ))
  symm
  calc
    _ = (inner ℂ u (evalSpectrum R hR f u)).re := vectorMeasure_integral R hR u f
    _ = _ := by
      rw [centreRetarded,cfc_apply (ha := hR) (hf := (compactSine_continuous p t).continuousOn)]
      unfold evalSpectrum
      have he : f = (⟨(spectrum ℝ R).domRestrict (compactSine p t),
        (compactSine_continuous p t).continuousOn.domRestrict⟩ : C(spectrum ℝ R,ℝ)) := by
        ext z
        rfl
      rw [he]

theorem centreRetarded_past (R : H →L[ℂ] H) (p t : ℝ) (ht : t≤0) :
    centreRetarded R p t = 0 :=
  norm_le_zero_iff.mp ((centreRetarded_norm R p t).trans_eq (max_eq_right ht))

end Hilbert

#print axioms compactSine_continuous
#print axioms centreRetarded_norm
#print axioms centreRetarded_spectral
#print axioms centreRetarded_past
end
end SAQG.Release.CentreRetardedMultiplier
