import Dynamics.OrderPoleTime

/-! A positive response is proved from the actual measured weights,
so inversion in the literal displacement comparison cannot hide
a zero or a chosen sign convention. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

theorem portTimeHeat_pos (P : SpectralPort ι) (t : ℝ) :
    0 < portTimeHeat P.p P.mass t := by
  have hW : ∃ i, 0 < P.p i := by
    by_contra! h
    have h₀ (i : ι) : P.p i = 0 := le_antisymm (h i) (P.p_nonneg i)
    have H := P.p_unit
    simp only [h₀,Finset.sum_const_zero] at H
    norm_num at H
  obtain ⟨i,hi⟩ := hW
  unfold portTimeHeat
  exact Finset.sum_pos' (fun j _ => mul_nonneg (P.p_nonneg j) (Real.exp_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos hi (Real.exp_pos _)⟩

private theorem positiveIntegral_parameter (f : ℝ→ℝ) (hf : Continuous f) (h : ∀ u, 0 < f u) :
    0 < ∫ u, f u ∂parameterMeasure := by
  have hi : Integrable f parameterMeasure :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have H : Function.support f = univ := by
    ext u
    simp [Function.mem_support,(h u).ne']
  exact (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun u => (h u).le)) hi).2
    (by rw [H,measure_univ]; norm_num)

theorem actualPoleTime_positive (P : SpectralPort ι) (δ z : ℝ)
    (hd : 0 < δ) (hz : 0 ≤ z) (hg : ∀ i, δ ≤ P.mass i) :
    0 < actualPoleTimeResponse P z := by
  have hi := (pairPoleTime_integrable P δ z hd hz hg).2
  let F := fun t => pairTimeMarginal P t*(∫ u, fractionProbe t z u ∂parameterMeasure)
  have ht (t : ℝ) : 0 < F t := by
    unfold F pairTimeMarginal
    apply mul_pos
    · apply positiveIntegral_parameter
      · unfold pairTimeBias portTimeHeat; fun_prop
      · intro u
        exact mul_pos (portTimeHeat_pos P (t*u)) (portTimeHeat_pos P (t*(1-u)))
    · apply positiveIntegral_parameter
      · unfold fractionProbe parameterFraction; fun_prop
      · intro u
        exact Real.exp_pos _
  have hS : Function.support F=univ := by
    ext t
    simp [Function.mem_support,(ht t).ne']
  change 0 < ∫ t, F t ∂ringTime
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun t => (ht t).le)) hi).2
  rw [hS,ringTime,Measure.restrict_apply_univ,Real.volume_Ioi]
  simp

#print axioms actualPoleTime_positive
end SAQG.Full.Dynamics
