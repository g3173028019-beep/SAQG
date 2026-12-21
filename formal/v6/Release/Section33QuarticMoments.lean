import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Absolute high moments from a physical quartic signed density bound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
open Set Filter MeasureTheory
open scoped Topology
namespace SAQG.Release.Section33

theorem finite_high_moments_of_quartic_density (q : ℝ→ℝ) (C : ℝ) (hq : Measurable q)
    (hTail : Tendsto (fun s=>s^4*q s) atTop (𝓝 C)) :
    ∃ R≥1, ∀ k : ℕ, k≤2 → IntegrableOn (fun s : ℝ=>s^k*q s) (Ioi R) := by
  have hAbs : Tendsto (fun s=>|s^4*q s|) atTop (𝓝 |C|) := hTail.abs
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hAbs.eventually_le_const (lt_add_one |C|))
  let R := max T (1:ℝ)
  have hR : 1≤R := le_max_right _ _
  let B := |C|+1
  have hB : 0≤B := by unfold B; positivity
  refine ⟨R,hR,?_⟩
  intro k hk
  have hRef : IntegrableOn (fun s : ℝ=>B*s^(-(2:ℝ))) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ)< -1) (by linarith)).const_mul B
  refine hRef.mono' ((measurable_id.pow_const k).mul hq).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  have s1 : 1≤s := hR.trans (mem_Ioi.mp hs).le
  have s0 : 0<s := by linarith
  have A : s^4*|q s|≤B := by
    simpa only [abs_mul,abs_of_nonneg (pow_nonneg s0.le _)] using
      hT s ((le_max_left T 1).trans (mem_Ioi.mp hs).le)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg s0.le _)]
  rw [Real.rpow_neg s0.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
  calc
    s^k*|q s| ≤ s^2*|q s| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s1 hk) (abs_nonneg _)
    _ = (s^4*|q s|)*(s^2)⁻¹ := by field_simp [s0.ne']
    _ ≤ B*(s^2)⁻¹ := mul_le_mul_of_nonneg_right A (by positivity)

#print axioms finite_high_moments_of_quartic_density
end SAQG.Release.Section33
