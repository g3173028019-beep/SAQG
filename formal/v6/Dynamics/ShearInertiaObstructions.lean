import Dynamics.Moments
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! §15.1: the Cauchy--Schwarz inertia constraint does not require
a lower edge if both moments exist. A true positive point-particle
asymptotic mass density has infinite available-inertia demand. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 350000

theorem finite_positive_mass_inertia_variance (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ→ℝ) (h1 : Integrable f μ) (h2 : Integrable (fun s => f s ^ 2) μ)
    (F : ℝ) (H : μ.real univ≤F) :
    (∫ s, f s ∂μ)^2≤F*(∫ s, f s ^ 2 ∂μ) := by
  let n := μ.real univ
  let x := ∫ s, f s ∂μ
  let y := ∫ s, f s^2 ∂μ
  have Y : 0≤y := integral_nonneg fun s => sq_nonneg (f s)
  by_cases N : μ=0
  · simp [N]
  have np : 0<n := ENNReal.toReal_pos (Measure.measure_univ_pos.2 N).ne' (measure_lt_top _ _).ne
  let a := x/n
  have H1 : Integrable (fun s => 2*a*f s) μ := h1.const_mul _
  have C : Integrable (fun _ : ℝ => a^2) μ := integrable_const _
  have E : (∫ s, (f s-a)^2 ∂μ)=y-2*a*x+n*a^2 := by
    calc
      _ = ∫ s, f s^2-2*a*f s+a^2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun s => by ring)
      _ = _ := by
        have J := integral_add (h2.sub H1) C
        have K := integral_sub h2 H1
        simp only [Pi.sub_apply] at J K
        rw [J,K,integral_const_mul,integral_const]
        rfl
  have Q : 0≤y-2*a*x+n*a^2 := E ▸ integral_nonneg (fun s => sq_nonneg (f s-a))
  have S : 0≤n*y-x^2 := by
    calc
      0 ≤ n*(y-2*a*x+n*a^2) := mul_nonneg np.le Q
      _ = _ := by unfold a; field_simp [np.ne']; ring
  have W : n*y≤F*y := mul_le_mul_of_nonneg_right H Y
  linarith

theorem no_finite_shear_inertia_from_positive_quadratic_absorption
    (rho : ℝ→ℝ) (c : ℝ) (C : 0<c)
    (H : ∀ᶠ s in atTop, c≤rho s/(2*Real.pi*s^2)) :
    (∫⁻ s : ℝ, ENNReal.ofReal (rho s/(2*Real.pi*s^2)))=∞ := by
  obtain ⟨S,J⟩ := eventually_atTop.1 H
  apply top_unique
  calc
    ∞ = ∫⁻ s : ℝ in Ioi S, ENNReal.ofReal c := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioi,ENNReal.mul_top (ENNReal.ofReal_pos.2 C).ne']
    _ ≤ ∫⁻ s : ℝ in Ioi S, ENNReal.ofReal (rho s/(2*Real.pi*s^2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi S))] with s h
      exact ENNReal.ofReal_le_ofReal (J s h.le)
    _ ≤ _ := setLIntegral_le_lintegral _ _

#print axioms finite_positive_mass_inertia_variance
#print axioms no_finite_shear_inertia_from_positive_quadratic_absorption
end
end SAQG.Full.Dynamics
