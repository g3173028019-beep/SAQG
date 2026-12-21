import Dynamics.MixedPairSign
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Long稿 §21, `move:reserve`, `move:test`, `move:tangent`.
The moving-gap test uses the actual measured spectrum at each frozen setting.
No extra universal high-frequency stiffness, turnover law, or supporting
field is inferred. -/
noncomputable section
open Set Filter Topology MeasureTheory SAQG.Quantum
namespace SAQG.Full.Dynamics

theorem aperture_action_iff (P : PositiveShearMeasure) (M : ℝ) (hM : 0 ≤ M)
    (r : ℝ) :
    (∀ h : ℝ, ∀ v : ℝ → ℝ,
      r*h^2 + pairCM M * (∫ s, (h+v s)^2 ∂P.mu) ≥ 0) ↔ 0 ≤ r := by
  constructor
  · intro H
    simpa using H 1 (fun _ => -1)
  · intro hr h v
    have hC : 0 ≤ pairCM M := by unfold pairCM; positivity
    exact add_nonneg (mul_nonneg hr (sq_nonneg _)) (mul_nonneg hC (integral_nonneg (fun _ => sq_nonneg _)))

private theorem real_in_domain (P : PositiveShearMeasure) (z : ℝ) (hz : 0 ≤ z) :
    (z:ℂ) ∈ pairComplexDomain P := by
  apply pairComplexDomain_of_gap P
  simpa using (neg_lt_zero.mpr P.gap_pos).trans_le hz

theorem pairRealFactor_eq_measured (P : PositiveShearMeasure) (M z : ℝ) (hz : 0 ≤ z) :
    pairRealFactor P M z = pairCM M * P.response z := by
  have e : (fun t : ℝ => (t:ℂ)/((t:ℂ)+(z:ℂ))) = fun t => ((t/(t+z):ℝ):ℂ) := by
    funext t
    push_cast
    rfl
  unfold pairRealFactor PositiveShearMeasure.response
  rw [pairComplexFactor_integral P M _ (real_in_domain P z hz), e, integral_complex_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]

theorem positive_shear_tendsto_zero (P : PositiveShearMeasure) :
    Tendsto P.response atTop (𝓝 0) := by
  let _ := P.finite
  have D := tendsto_integral_filter_of_dominated_convergence
    (μ := P.mu) (F := fun z s : ℝ => s/(s+z)) (l := atTop)
    (f := fun _ : ℝ => (0:ℝ)) (fun _ : ℝ => (1:ℝ))
  have H := D
    (Eventually.of_forall (fun z => (show Measurable (fun s : ℝ => s/(s+z)) by fun_prop).aestronglyMeasurable))
    ((eventually_ge_atTop (0:ℝ)).mono (fun z hz => by
      filter_upwards [P.gap] with s hs
      have hsp := P.gap_pos.trans_le hs
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ s/(s+z))]
      exact (div_le_one (by positivity)).2 (by linarith)))
    (integrable_const (1:ℝ))
    (Eventually.of_forall (fun s => (tendsto_const_nhds.add_atTop tendsto_id).const_div_atTop s))
  change Tendsto (fun n : ℝ => ∫ s, s/(s+n) ∂P.mu) atTop (𝓝 0)
  simpa using H

theorem pairRealFactor_tendsto_zero (P : PositiveShearMeasure) (M : ℝ) :
    Tendsto (pairRealFactor P M) atTop (𝓝 0) := by
  have H : Tendsto (fun z => pairCM M * P.response z) atTop (𝓝 (pairCM M * 0)) :=
    tendsto_const_nhds.mul (positive_shear_tendsto_zero P)
  rw [mul_zero] at H
  exact H.congr' ((eventually_ge_atTop (0:ℝ)).mono (fun z hz => (pairRealFactor_eq_measured P M z hz).symm))

/-- Deficit gives exactly one *positive spacelike* zero. This is not the
truncation pole or a negative-real gap zero of the analytic model. -/
theorem unique_positive_reserve_zero (P : PositiveShearMeasure) (M r : ℝ)
    (hM : 0 < M) (hμ : P.mu ≠ 0) (hr : r < 0) (hir : 0 < r + pairRealFactor P M 0) :
    ∃! z : ℝ, 0 < z ∧ r + pairRealFactor P M z = 0 := by
  let f := fun z => r + pairRealFactor P M z
  have ht : Tendsto f atTop (𝓝 r) := by
    have h := (show Tendsto (fun _ : ℝ => r) atTop (𝓝 r) from tendsto_const_nhds).add
      (pairRealFactor_tendsto_zero P M)
    simpa [f] using h
  have he : ∀ᶠ z in atTop, z ≥ (1:ℝ) ∧ f z < 0 :=
    (eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds hr))
  obtain ⟨b,hb,hfb⟩ := he.exists
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hc : ContinuousOn f (Icc 0 b) := by
    intro z hz
    exact ((pairRealFactor_hasDeriv P M z (real_in_domain P z hz.1)).continuousAt.const_add r).continuousWithinAt
  obtain ⟨z,hz,hfz⟩ := intermediate_value_Icc' hb0.le hc
    (show (0:ℝ) ∈ Icc (f b) (f 0) from ⟨hfb.le,hir.le⟩)
  have hz0 : 0 < z := by
    by_contra! H
    have ez : z = 0 := le_antisymm H hz.1
    rw [ez] at hfz
    exact hir.ne' hfz
  have ha := pairRealFactor_strictAntiOn_gap P M hM hμ (Ici 0) (convex_Ici _)
    (fun t ht => real_in_domain P t ht)
  refine ⟨z,⟨hz0,hfz⟩,?_⟩
  intro y hy
  apply ha.injOn hy.1.le hz0.le
  linarith [hy.2,show r + pairRealFactor P M z = 0 from hfz]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Instantiated with the same pair kernel measured by the guide and the same
one-time constant reserve. The zero applies to the actual full kernel. -/
theorem actual_pair_with_deficit_unique_zero (S : SpectralPort ι)
    (M x a b δ r : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hr : r < 0)
    (hir : 0 < r + M*guideWorkJ S.dynamics x a b/(4*Real.pi)) :
    ∃! z : ℝ, 0 < z ∧ r*z + pairKernelZ S.dynamics M x a b z = 0 := by
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  have Hbase : pairRealFactor P M 0 = M*guideWorkJ S.dynamics x a b/(4*Real.pi) := by
    unfold pairRealFactor
    rw [Complex.ofReal_zero,mixed_pair_complex_factor_calibrated S M x a b δ hx ha.le hb.le hd hg,
      Complex.ofReal_re]
  obtain ⟨z,hz,Hu⟩ := unique_positive_reserve_zero P M r hM
    (physical_mixed_mass_nonzero S x a b δ hx ha hb hd hg) hr (by rwa [Hbase])
  have switch (t : ℝ) (ht : 0 < t) :
      (r*t + pairKernelZ S.dynamics M x a b t = 0) ↔ (r + pairRealFactor P M t = 0) := by
    rw [pairKernel_single_shear_measure S M x a b δ t hx hd hg ht.le,
      pairRealFactor_eq_measured P M t ht.le]
    change (r*t + t*pairCM M*P.response t = 0) ↔ _
    rw [show r*t + t*pairCM M*P.response t = t*(r + pairCM M*P.response t) by ring]
    simp [ht.ne']
  exact ⟨z,⟨hz.1,(switch z hz.1).mpr hz.2⟩,fun y hy => Hu y ⟨hy.1,(switch y hy.1).mp hy.2⟩⟩

#print axioms aperture_action_iff
#print axioms actual_pair_with_deficit_unique_zero

end SAQG.Full.Dynamics
