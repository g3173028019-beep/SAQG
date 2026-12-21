import Dynamics.MovingGapCharge

/-! §21 `move:jensen`: the actual quantum load probability, not only
finite partitions. No condition is imposed on the variance beyond genuine
spread and integrability of the stated expectations. -/
noncomputable section
open Set Filter Topology MeasureTheory SAQG.Quantum

namespace SAQG.Full.Dynamics

private theorem actual_pair_tangent_lt (P : Support ℝ) (M x t a b δ : ℝ)
    (hM : 0 < M) (hx : 0 < x) (ht : 0 < t) (hne : t ≠ x)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    let F := fun u => M*guideWorkJ P u a b/(4*Real.pi)
    F x + deriv F x * (t-x) < F t := by
  let F := fun u => M*guideWorkJ P u a b/(4*Real.pi)
  have H := actual_pair_inertia_strictConvex P M a b δ hM ha hb hd hg
  have D : DifferentiableAt ℝ F x :=
    (actual_guide_positive_gap_derivative_exact P M x a b δ hx ha hb hd hg).differentiableAt
  change F x + deriv F x * (t-x) < F t
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := H.slope_lt_deriv ht hx h D
    rw [slope_def_field] at hs
    have H' := (div_lt_iff₀ (sub_pos.mpr h)).1 hs
    linarith
  · have hs := H.deriv_lt_slope hx ht h D
    rw [slope_def_field] at hs
    have H' := (lt_div_iff₀ (sub_pos.mpr h)).1 hs
    linarith

/-- Measurable positive quantum loading with genuine spread cannot keep
the averaged total kinetic reserve at its saturated mean-setting value. -/
theorem actual_pair_packet_minimum_reserve {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Support ℝ)
    (M a b δ τ : ℝ) (load : A → ℝ)
    (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2)
    (hload : Integrable load μ) (hpos : ∀ᵐ q ∂μ, 0 < load q)
    (hspread : μ {q | load q ≠ ∫ j, load j ∂μ} ≠ 0)
    (hI : Integrable (fun q => M*guideWorkJ P (load q) a b/(4*Real.pi)) μ)
    (havg : (∫ q, M*guideWorkJ P (load q) a b/(4*Real.pi) ∂μ) ≤ τ) :
    let F := fun u => M*guideWorkJ P u a b/(4*Real.pi)
    let mean := ∫ q, load q ∂μ
    τ - F mean ≥ (∫ q, F (load q) ∂μ) - F mean ∧
      0 < (∫ q, F (load q) ∂μ) - F mean := by
  let F := fun u => M*guideWorkJ P u a b/(4*Real.pi)
  let x := ∫ q, load q ∂μ
  let excess := fun q => F (load q) - (F x + deriv F x * (load q-x))
  have hS : Function.support load =ᵐ[μ] univ := by
    filter_upwards [hpos] with q hq
    exact iff_true_intro hq.ne'
  have hx : 0 < x := by
    unfold x
    rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono (fun _ h => h.le)) hload,
      measure_congr hS, measure_univ]
    exact zero_lt_one
  have hp : ∀ᵐ q ∂μ, 0 ≤ excess q ∧ (excess q ≠ 0 ↔ load q ≠ x) := by
    filter_upwards [hpos] with q hq
    by_cases e : load q = x
    · simp [excess,e]
    · have H := actual_pair_tangent_lt P M x (load q) a b δ hM hx hq e ha hb hd hg
      have H' : 0 < excess q := sub_pos.2 H
      exact ⟨H'.le, by simp [H'.ne',e]⟩
  have hdiff : Integrable (fun q => load q - x) μ := hload.sub (integrable_const x)
  have hL : Integrable (fun q => F x + deriv F x * (load q-x)) μ :=
    (integrable_const (F x)).add (hdiff.const_mul _)
  have hE : Integrable excess μ := hI.sub hL
  have hEs : Function.support excess =ᵐ[μ] {q | load q ≠ x} := by
    exact hp.mono fun _ H => H.2
  have hPe : 0 < ∫ q, excess q ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h => h.1)) hE,measure_congr hEs]
    exact pos_iff_ne_zero.2 hspread
  have hμr : μ.real univ = 1 := by simp [Measure.real_def]
  have hZ : ∫ q, deriv F x * (load q-x) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub hload (integrable_const x)]
    simp only [integral_const, hμr, one_smul]
    change deriv F x * (x-x) = 0
    ring
  unfold excess at hPe
  rw [integral_sub hI hL, integral_add (integrable_const (F x)) (hdiff.const_mul _), hZ,
    integral_const, hμr, one_smul, add_zero] at hPe
  exact ⟨by linarith [show (∫ q, F (load q) ∂μ) ≤ τ from havg], hPe⟩

#print axioms actual_pair_packet_minimum_reserve

end SAQG.Full.Dynamics
