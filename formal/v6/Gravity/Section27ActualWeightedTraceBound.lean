import Gravity.Section27ActualLinearCovectorTrace

/-! A single active compact native chart is controlled by the very same
shared L² trace. For coercivity a finite factor is sufficient, even
before the stronger identification of cover-independent physical energy.
No chart equality is inferred from this domination. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen

local instance weightedTraceMeasure : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance weightedTraceBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

def actualSinglePatchQuadratic (B : ActualCovectorPatch) (u : actualSmoothHeightL2Core)
    (x : FourCoreScreen) : ℝ :=
  dirichletQuad (actualTraceA B x) (actualTraceB B x) (actualTraceC B x)
    (actualRestrictedCovector B u capE₀ x) (actualRestrictedCovector B u capE₁ x)

theorem actual_single_patch_quadratic_nonnegative (B : ActualCovectorPatch)
    (u : actualSmoothHeightL2Core) (x : FourCoreScreen) : 0≤actualSinglePatchQuadratic B u x := by
  classical
  by_cases hx : x∈B.region
  · obtain ⟨ha,hd⟩ := actual_trace_coefficients_positive B hx
    unfold actualSinglePatchQuadratic
    rw [← WeakEnergy.actual_chart_energy_trace_norm_sq _ _ _ _ _ ha hd]
    positivity
  · simp [actualSinglePatchQuadratic,actualRestrictedCovector,hx,dirichletQuad]

theorem actual_single_patch_quadratic_measurable (B : ActualCovectorPatch)
    (u : actualSmoothHeightL2Core) : Measurable (actualSinglePatchQuadratic B u) := by
  obtain ⟨ma,mb,mc⟩ := actual_trace_coefficients_measurable B
  have mp := actual_restricted_covector_measurable B u capE₀
  have mq := actual_restricted_covector_measurable B u capE₁
  unfold actualSinglePatchQuadratic dirichletQuad
  exact (((ma.mul (mp.pow_const 2)).add (((measurable_const (a := (2:ℝ))).mul mb |>.mul mp).mul mq)).add
    (mc.mul (mq.pow_const 2)))

private theorem cover_count_le_card {I : Type*} [Fintype I]
    (A : I→ActualCovectorPatch) (x : FourCoreScreen) :
    (∑ i,AtlasTrace.inChart (fun j=>(A j).region) i x)≤(Fintype.card I:ℝ) := by
  classical
  calc
    _ ≤ ∑ _i : I, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : x∈(A i).region <;> simp [AtlasTrace.inChart,h]
    _ = _ := by simp

theorem actual_shared_atlas_energy_nonnegative {I : Type*} [Fintype I]
    (A : I→ActualCovectorPatch) (u : actualSmoothHeightL2Core) (x : FourCoreScreen) :
    0≤actualCovectorAtlasEnergy A u x := by
  change 0≤∑ i,actualCovectorWeight A i x*actualSinglePatchQuadratic (A i) u x
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (AtlasTrace.coverWeight_nonneg _ _ _)
    (actual_single_patch_quadratic_nonnegative (A i) u x))

theorem actual_single_patch_energy_le_card_weighted {I : Type*} [Fintype I]
    (A : I→ActualCovectorPatch) (hA : ∀ x,∃ i,x∈(A i).region)
    (u : actualSmoothHeightL2Core) (i : I) {x : FourCoreScreen} (hx : x∈(A i).region) :
    actualSinglePatchQuadratic (A i) u x≤
      (Fintype.card I:ℝ)*actualCovectorAtlasEnergy A u x := by
  classical
  let C := ∑ j,AtlasTrace.inChart (fun k=>(A k).region) j x
  have hc : 0<C := AtlasTrace.cover_count_pos _ hA x
  have hC : C≤(Fintype.card I:ℝ) := cover_count_le_card A x
  have hi : actualCovectorWeight A i x=1/C := by
    simp [actualCovectorWeight,AtlasTrace.coverWeight,AtlasTrace.inChart,hx,C]
  have hT : actualCovectorWeight A i x*actualSinglePatchQuadratic (A i) u x≤
      actualCovectorAtlasEnergy A u x := by
    change _≤∑ j,actualCovectorWeight A j x*actualSinglePatchQuadratic (A j) u x
    exact Finset.single_le_sum (fun j _=>mul_nonneg (AtlasTrace.coverWeight_nonneg _ _ _)
      (actual_single_patch_quadratic_nonnegative (A j) u x)) (Finset.mem_univ _)
  rw [hi,one_div,mul_comm C⁻¹,←div_eq_mul_inv] at hT
  exact ((div_le_iff₀ hc).mp hT).trans (by
    rw [mul_comm (actualCovectorAtlasEnergy A u x) C]
    exact mul_le_mul_of_nonneg_right hC (actual_shared_atlas_energy_nonnegative A u x))

theorem actual_single_patch_energy_le_shared {I : Type*} [Fintype I]
    (A : I→ActualCovectorPatch) (hA : ∀ x,∃ i,x∈(A i).region)
    (u : actualSmoothHeightL2Core) (i : I) (x : FourCoreScreen) :
    actualSinglePatchQuadratic (A i) u x≤
      (Fintype.card I:ℝ)*actualCovectorAtlasEnergy A u x := by
  classical
  by_cases hx : x∈(A i).region
  · exact actual_single_patch_energy_le_card_weighted A hA u i hx
  · simp only [actualSinglePatchQuadratic,actualRestrictedCovector,indicator_of_notMem hx,
      dirichletQuad,zero_pow (by decide : 2≠0),mul_zero,add_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (actual_shared_atlas_energy_nonnegative A u x)

theorem actual_single_patch_energy_integrable {I : Type*} [Fintype I]
    (A : I→ActualCovectorPatch) (hA : ∀ x,∃ i,x∈(A i).region)
    (u : actualSmoothHeightL2Core) (i : I) :
    Integrable (actualSinglePatchQuadratic (A i) u) actualFourCoreQuietArea := by
  refine ((actual_covector_atlas_energy_integrable A hA u).const_mul (Fintype.card I:ℝ)).mono'
    (actual_single_patch_quadratic_measurable _ _).aestronglyMeasurable ?_
  exact ae_of_all _ (fun x=>by
    rw [Real.norm_of_nonneg (actual_single_patch_quadratic_nonnegative _ _ _)]
    exact actual_single_patch_energy_le_shared A hA u i x)

theorem actual_single_patch_integral_le_shared_trace {I : Type*} [Fintype I]
    (A : I→ActualCovectorPatch) (hA : ∀ x,∃ i,x∈(A i).region)
    (u : actualSmoothHeightL2Core) (i : I) (R : Set FourCoreScreen) :
    (∫ x in R,actualSinglePatchQuadratic (A i) u x ∂actualFourCoreQuietArea)≤
      (Fintype.card I:ℝ)*(∫ x,‖actualLinearCovectorTrace A hA u x‖^2 ∂actualFourCoreQuietArea) := by
  have hI := actual_single_patch_energy_integrable A hA u i
  have hB := (actual_covector_atlas_energy_integrable A hA u).const_mul (Fintype.card I:ℝ)
  have hQ := integral_mono hI hB (actual_single_patch_energy_le_shared A hA u i)
  rw [integral_const_mul] at hQ
  rw [actual_linear_covector_trace_dirichlet_integral]
  exact (setIntegral_le_integral hI
    (ae_of_all _ (actual_single_patch_quadratic_nonnegative (A i) u))).trans hQ

#print axioms actual_single_patch_quadratic_nonnegative
#print axioms actual_single_patch_quadratic_measurable
#print axioms actual_shared_atlas_energy_nonnegative
#print axioms actual_single_patch_energy_le_card_weighted
#print axioms actual_single_patch_energy_le_shared
#print axioms actual_single_patch_energy_integrable
#print axioms actual_single_patch_integral_le_shared_trace
end SAQG.Full.Gravity.ProductScreen
end
