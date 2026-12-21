import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic

/-! The precise two-scale inference in normal:limit. First send mesh
scale to zero against the localized flat test at fixed localization
radius. Then shrink the radius using uniform physical error budgets.
This lemma does not assert the required geometric estimates. -/
namespace SAQG.Gravity.ReggeTwoScaleLimit
open Filter Set
open scoped Topology

theorem tendsto_of_localized_flat_limits {ι : Type*} (l : Filter ι)
    (f : ι → ℝ) (L Cmesh Ccont : ℝ)
    (h : ∀ r>0, ∃ flat : ι → ℝ, ∃ Lr : ℝ,
      Tendsto flat l (𝓝 Lr) ∧
      (∀ᶠ k in l, |f k-flat k| ≤ Cmesh*r^2) ∧
      |Lr-L| ≤ Ccont*r^2) :
    Tendsto f l (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun r : ℝ => (Cmesh+Ccont)*r^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => (Cmesh+Ccont)*r^2) := by fun_prop
    have hh : Tendsto (fun r : ℝ => (Cmesh+Ccont)*r^2) (𝓝[>] (0:ℝ))
        (𝓝 ((Cmesh+Ccont)*(0:ℝ)^2)) := hc.continuousAt.continuousWithinAt
    simpa using hh
  have hSmall := hlim.eventually (Iio_mem_nhds (show 0<ε/2 by positivity))
  haveI : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨r,hrSmall,hr⟩ :=
    (hSmall.and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  obtain ⟨g,Lr,hg,hFG,hGL⟩ := h r hr
  have hTG := (Metric.tendsto_nhds.1 hg) (ε/2) (by positivity)
  filter_upwards [hFG,hTG] with k hk hk'
  have hT₁ := dist_triangle (f k) (g k) L
  have hT₂ := dist_triangle (g k) Lr L
  simp only [Real.dist_eq] at hk' hT₁ hT₂ ⊢
  change (Cmesh+Ccont)*r^2<ε/2 at hrSmall
  nlinarith [mul_add (r^2) Cmesh Ccont]

#print axioms tendsto_of_localized_flat_limits
end SAQG.Gravity.ReggeTwoScaleLimit
