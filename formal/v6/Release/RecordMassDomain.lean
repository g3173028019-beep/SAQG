import Release.RecordMassGraph
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Finite spectral truncations in the true maximal multiplication
domain converge to every L² state. No ambient sigma-finiteness needed. -/
namespace SAQG.Release.RecordMassGraph
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
noncomputable section
attribute [local irreducible] multiplicationGraph
set_option maxHeartbeats 900000
variable {α : Type*} [MeasurableSpace α]

private theorem l2_square (μ : Measure α) (x : H μ) :
    ‖x‖^2 = ∫ t, ‖x t‖^2 ∂μ := by
  calc
    ‖x‖^2 = (inner ℂ x x).re := by simp [← Complex.ofReal_pow]
    _ = (∫ t, (‖x t‖^2 : ℝ) ∂μ) := by
      rw [MeasureTheory.L2.inner_def]
      have h : (fun t => inner ℂ (x t) (x t)) = (fun t => ((‖x t‖^2 : ℝ) : ℂ)) := by
        funext t
        exact (inner_self_eq_norm_sq_to_K (x t)).trans (Complex.ofReal_pow _ _).symm
      rw [h, integral_complex_ofReal, Complex.ofReal_re]

theorem multiplication_domain_dense (μ : Measure α) (c : α→ℂ) (hc : Measurable c) :
    Dense {x : H μ | ∃ y : H μ, (x,y) ∈ multiplicationGraph μ c} := by
  intro x
  let s (n : ℕ) := {t : α | ‖c t‖ ≤ (n:ℝ)}
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_le hc.norm measurable_const
  let g (n : ℕ) := (s n).indicator (x : α→ℂ)
  have hg (n : ℕ) : MemLp (g n) 2 μ := (Lp.memLp x).indicator (hs n).nullMeasurableSet
  let xₙ (n : ℕ) : H μ := (hg n).toLp (g n)
  have hA (n : ℕ) : xₙ n =ᵐ[μ] g n := (hg n).coeFn_toLp
  have hY (n : ℕ) : MemLp (fun t => c t*g n t) 2 μ := by
    apply (((Lp.memLp x).norm).const_mul (n:ℝ)).mono'
      (hc.aestronglyMeasurable.mul (hg n).aestronglyMeasurable)
    filter_upwards with t
    change ‖c t*g n t‖ ≤ (n:ℝ)*‖x t‖
    by_cases ht : t∈s n
    · rw [show g n t=x t from indicator_of_mem ht _, norm_mul]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    · simp [g,indicator_of_notMem ht, mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)]
  have hdom (n : ℕ) : xₙ n ∈ {x : H μ | ∃ y : H μ, (x,y) ∈ multiplicationGraph μ c} := by
    refine ⟨(hY n).toLp _, ?_⟩
    unfold multiplicationGraph
    change ∀ᵐ t ∂μ, ((hY n).toLp _) t=c t*xₙ n t
    filter_upwards [(hY n).coeFn_toLp,hA n] with t ht hxt
    rw [ht,hxt]
  have hs' (n : ℕ) : MeasurableSet (s n)ᶜ := (hs n).compl
  have hanti : Antitone (fun n => (s n)ᶜ) := by
    intro i j hij
    apply compl_subset_compl.mpr
    intro t ht
    change ‖c t‖ ≤ (i:ℝ) at ht
    change ‖c t‖ ≤ (j:ℝ)
    exact ht.trans (Nat.cast_le.mpr hij)
  have hEmpty : (⋂ n, (s n)ᶜ) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro t ht
    obtain ⟨n,hn⟩ := exists_nat_ge ‖c t‖
    exact (mem_iInter.mp ht n) hn
  have hI : Integrable (fun t => ‖x t‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).1 (Lp.memLp x)
  have hTail : Tendsto (fun n => ∫ t in (s n)ᶜ, ‖x t‖^2 ∂μ) atTop (𝓝 (0:ℝ)) := by
    simpa only [hEmpty, setIntegral_empty] using hanti.tendsto_setIntegral hs' hI.integrableOn
  have hDist (n : ℕ) : dist (xₙ n) x ^ 2 = ∫ t in (s n)ᶜ, ‖x t‖^2 ∂μ := by
    rw [dist_eq_norm,l2_square,←integral_indicator (hs' n)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (xₙ n) x,hA n] with t ht ht'
    change ‖(xₙ n-x) t‖^2 = _
    rw [ht,Pi.sub_apply,ht']
    by_cases h : t∈s n
    · simp [g,h]
    · simp [g,h]
  have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hTail
  have hConv : Tendsto xₙ atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Function.comp_def,←hDist,Real.sqrt_sq (dist_nonneg : 0≤dist (xₙ _) x),
      Real.sqrt_zero] using hSqrt
  exact mem_closure_of_tendsto hConv (Eventually.of_forall hdom)

#print axioms multiplication_domain_dense
end
end SAQG.Release.RecordMassGraph
