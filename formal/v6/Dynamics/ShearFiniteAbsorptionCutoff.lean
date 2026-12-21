import Dynamics.ShearInertiaObstructions

/-! Literal finite-cutoff version of the original §15.1 inertia
obstruction. The clamped mass, not a subtraction in γ, is what
exceeds each fixed static budget. -/
namespace SAQG.Full.Dynamics

open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem finite_cutoff_exhausts_shear_inertia_budget
    (rho : ℝ → ℝ) (c F : ℝ) (C : 0 < c) (HF : 0 ≤ F)
    (H : ∀ᶠ s in atTop, c ≤ rho s / (2*Real.pi*s^2)) :
    ∃ U : ℝ, 0 < U ∧ ENNReal.ofReal F <
      ∫⁻ s in Ioo (0:ℝ) U, ENNReal.ofReal (rho s / (2*Real.pi*s^2)) := by
  obtain ⟨a, A⟩ := eventually_atTop.1 H
  let S := max 0 a
  let U := S+(F+1)/c
  have K : S < U := lt_add_of_pos_right _ (div_pos (by linarith) C)
  have N : 0 ≤ S := le_max_left _ _
  refine ⟨U,N.trans_lt K,?_⟩
  calc
    ENNReal.ofReal F < ENNReal.ofReal (F+1) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg HF).2 (by linarith)
    _ = ∫⁻ s in Ioo S U, ENNReal.ofReal c := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,←ENNReal.ofReal_mul C.le]
      congr 1
      have E : U-S=(F+1)/c := by unfold U; ring
      rw [E]
      field_simp
    _ ≤ ∫⁻ s in Ioo S U, ENNReal.ofReal (rho s / (2*Real.pi*s^2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo :
        MeasurableSet (Ioo S U))] with s T
      exact ENNReal.ofReal_le_ofReal (A s ((le_max_right 0 a).trans T.1.le))
    _ ≤ ∫⁻ s in Ioo (0:ℝ) U, ENNReal.ofReal (rho s / (2*Real.pi*s^2)) :=
      lintegral_mono_set (Ioo_subset_Ioo_left N)

theorem quadratic_point_absorption_exhausts_shear_at_finite_cutoff
    (rho : ℝ → ℝ) (c F : ℝ) (C : 0 < c) (HF : 0 ≤ F)
    (H : Tendsto (fun s => rho s/s^2) atTop (𝓝 c)) :
    ∃ U : ℝ, 0 < U ∧ ENNReal.ofReal F <
      ∫⁻ s in Ioo (0:ℝ) U, ENNReal.ofReal (rho s / (2*Real.pi*s^2)) := by
  have N : 0 < 2*Real.pi := by positivity
  have L : 0 < c/(2*Real.pi) := div_pos C N
  have T : Tendsto (fun s=>rho s/(2*Real.pi*s^2)) atTop (𝓝 (c/(2*Real.pi))) := by
    convert H.div_const (2*Real.pi) using 1
    funext s
    rw [div_div,mul_comm (s^2)]
  have E : c/(2*Real.pi)/2 < c/(2*Real.pi) := by linarith
  refine finite_cutoff_exhausts_shear_inertia_budget rho _ F (half_pos L) HF ?_
  have M : ∀ᶠ s in atTop, rho s/(2*Real.pi*s^2) ∈ Ioi (c/(2*Real.pi)/2) :=
    T (Ioi_mem_nhds E)
  exact M.mono fun _ J=>le_of_lt J

#print axioms quadratic_point_absorption_exhausts_shear_at_finite_cutoff

end SAQG.Full.Dynamics
