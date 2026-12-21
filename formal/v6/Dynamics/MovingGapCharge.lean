import Dynamics.StaticGuide
import Dynamics.MixedPairSign
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

/-! §21 tangent condition. Differentiates the actual guide probability and
rectangular exposure at the same reference, rather than assuming a falling
inertia as a separate input. -/

noncomputable section
open Set Filter Topology MeasureTheory SAQG.Quantum
namespace SAQG.Full.Dynamics

private def gapSum (q : (ℝ×ℝ)×ℝ) := q.2 + q.1.1 + q.1.2

private def pairLoadMeasure (P : Support ℝ) (a b δ : ℝ) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) : Measure ((ℝ×ℝ)×ℝ) :=
  (exposureMeasure a b).prod (guideCDF P δ hd hg).measure

private theorem pairLoad_finite (P : Support ℝ) (a b δ : ℝ) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    IsFiniteMeasure (pairLoadMeasure P a b δ hd hg) := by
  have hν : IsFiniteMeasure (guideCDF P δ hd hg).measure :=
    ⟨by rw [guide_measure_unit]; norm_num⟩
  unfold pairLoadMeasure exposureMeasure
  infer_instance

private theorem pairLoad_ae_nonneg (P : Support ℝ) (a b δ : ℝ) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    ∀ᵐ q ∂pairLoadMeasure P a b δ hd hg, 0 ≤ gapSum q := by
  have hν : IsFiniteMeasure (guideCDF P δ hd hg).measure :=
    ⟨by rw [guide_measure_unit]; norm_num⟩
  have hy : ∀ᵐ y ∂(guideCDF P δ hd hg).measure, guideF P 0 ≤ y := by
    rw [ae_iff]
    simp only [not_le]
    change (guideCDF P δ hd hg).measure (Iio (guideF P 0)) = 0
    exact guide_measure_open_below P δ hd hg
  have hy₀ : 0 ≤ guideF P 0 := by rw [guideF_at_zero]; positivity
  have hr := exposure_support_inner a b
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  unfold pairLoadMeasure
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const (by unfold gapSum; fun_prop))).2
  filter_upwards [hr] with r h
  filter_upwards [hy] with y hh
  unfold gapSum
  linarith [h.1.1,h.2.1]

private theorem pairLoad_nezero (P : Support ℝ) (a b δ : ℝ) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) (ha : 0 < a) (hb : 0 < b) :
    pairLoadMeasure P a b δ hd hg ≠ 0 := by
  apply Measure.measure_univ_pos.mp
  unfold pairLoadMeasure exposureMeasure
  have hν : IsFiniteMeasure (guideCDF P δ hd hg).measure :=
    ⟨by rw [guide_measure_unit]; norm_num⟩
  rw [← univ_prod_univ, Measure.prod_prod, guide_measure_unit, mul_one,
    ← univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Ioc, Real.volume_Ioc,
    sub_zero,sub_zero]
  rw [pos_iff_ne_zero, ne_eq, mul_eq_zero]
  exact not_or.mpr ⟨(ENNReal.ofReal_pos.mpr ha).ne', (ENNReal.ofReal_pos.mpr hb).ne'⟩

private theorem loadPower_integrable {α : Type*} {m : MeasurableSpace α}
    (μ : Measure α) [IsFiniteMeasure μ] (C : α → ℝ) (hC : Measurable C)
    (hC₀ : ∀ᵐ q ∂μ, 0 ≤ C q) (x : ℝ) (hx : 0 < x) (n : ℕ) :
    Integrable (fun q => ((x+C q)^n)⁻¹) μ := by
  refine (integrable_const ((x^n)⁻¹)).mono'
    (show Measurable (fun q => ((x+C q)^n)⁻¹) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [hC₀] with q hq
  have h1 : x ≤ x+C q := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hx.le h1 n)

private theorem loadPower_hasDeriv {α : Type*} {m : MeasurableSpace α}
    (μ : Measure α) [IsFiniteMeasure μ] (C : α → ℝ) (hC : Measurable C)
    (hC₀ : ∀ᵐ q ∂μ, 0 ≤ C q) (x : ℝ) (hx : 0 < x) (n : ℕ) :
    HasDerivAt (fun t : ℝ => ∫ q, ((t+C q)^(n+1))⁻¹ ∂μ)
      (-((n+1:ℕ):ℝ) * ∫ q, ((x+C q)^(n+2))⁻¹ ∂μ) x := by
  let G := fun (t : ℝ) (q : α) => -((n+1:ℕ):ℝ) * ((t+C q)^(n+2))⁻¹
  have hg (t : ℝ) : AEStronglyMeasurable (G t) μ :=
    (show Measurable (G t) by unfold G; fun_prop).aestronglyMeasurable
  have hb (q : α) (hq : 0 ≤ C q) (t : ℝ) (ht : t ∈ Ioi (x/2)) :
      ‖G t q‖ ≤ ((n+1:ℕ):ℝ) * ((x/2)^(n+2))⁻¹ := by
    have hh : 0 < x/2 := by positivity
    have H : 0 < t+C q := by linarith [show x/2<t from ht]
    have H' : x/2 ≤ t+C q := by linarith [show x/2<t from ht]
    rw [show ‖G t q‖ = ((n+1:ℕ):ℝ) * ((t+C q)^(n+2))⁻¹ by
      unfold G
      rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ ((n+1:ℕ):ℝ)),
          abs_of_nonneg (by positivity : 0 ≤ ((t+C q)^(n+2))⁻¹)]]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hh.le H' _)) (by positivity)
  have hpoint (q : α) (hq : 0 ≤ C q) (t : ℝ) (ht : t ∈ Ioi (x/2)) :
      HasDerivAt (fun u : ℝ => ((u+C q)^(n+1))⁻¹) (G t q) t := by
    have h : 0 < t+C q := by linarith [show x/2<t from ht]
    have H := (((hasDerivAt_id t).add_const (C q)).pow (n+1)).inv (pow_ne_zero _ h.ne')
    convert H using 1
    · rfl
    · simp only [id_eq, Nat.add_sub_cancel, mul_one]
      change -((n+1:ℕ):ℝ) * ((t+C q)^(n+2))⁻¹ =
        -(↑(n+1) * (t+C q)^n) / ((t+C q)^(n+1))^2
      rw [show n+2 = (n+1)+1 by omega, pow_succ, pow_succ, pow_two]
      field_simp [h.ne',pow_ne_zero _ h.ne']
      <;> ring
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun (t : ℝ) (q : α) => ((t+C q)^(n+1))⁻¹)
    (s := Ioi (x/2)) (bound := fun _ => ((n+1:ℕ):ℝ) * ((x/2)^(n+2))⁻¹)
    (Ioi_mem_nhds (by linarith : x/2<x))
    (Eventually.of_forall (fun t => (show Measurable (fun q => ((t+C q)^(n+1))⁻¹) by fun_prop).aestronglyMeasurable))
    (loadPower_integrable μ C hC hC₀ x hx _) (F' := G) (hg x)
    (hC₀.mono hb) (integrable_const _) (hC₀.mono hpoint)).2
  simpa only [G,integral_const_mul] using H

/-- Inverse powers of the actual distribution of the exposed guide gap. -/
def measuredGuideLoadMoment (P : Support ℝ) (x a b δ : ℝ) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) (n : ℕ) : ℝ :=
  ∫ q, ((x+gapSum q)^n)⁻¹ ∂pairLoadMeasure P a b δ hd hg

private theorem measuredGuideLoadMoment_pos (P : Support ℝ) (x a b δ : ℝ)
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) (n : ℕ) :
    0 < measuredGuideLoadMoment P x a b δ hd hg n := by
  let μ := pairLoadMeasure P a b δ hd hg
  let _ : IsFiniteMeasure μ := pairLoad_finite P a b δ hd hg
  have hC : Measurable gapSum := by unfold gapSum; fun_prop
  have hC₀ := pairLoad_ae_nonneg P a b δ hd hg
  have hI := loadPower_integrable μ gapSum hC hC₀ x hx n
  have hPos : ∀ᵐ q ∂μ, 0 < ((x+gapSum q)^n)⁻¹ :=
    hC₀.mono fun q hq => by
      have Hq : 0 < x+gapSum q := by linarith
      exact inv_pos.mpr (pow_pos Hq _)
  have hSupp : Function.support (fun q => ((x+gapSum q)^n)⁻¹) =ᵐ[μ] univ := by
    filter_upwards [hPos] with q h
    exact iff_true_intro h.ne'
  unfold measuredGuideLoadMoment
  rw [integral_pos_iff_support_of_nonneg_ae (hPos.mono (fun _ h => h.le)) hI,measure_congr hSupp]
  exact Measure.measure_univ_pos.2 (pairLoad_nezero P a b δ hd hg ha hb)

theorem actual_guide_positive_gap_derivative_exact (P : Support ℝ) (M x a b δ : ℝ)
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    HasDerivAt (fun t => M*guideWorkJ P t a b/(4*Real.pi))
      (-pairCM M * measuredGuideLoadMoment P x a b δ hd hg 2) x := by
  let μ := pairLoadMeasure P a b δ hd hg
  let _ : IsFiniteMeasure μ := pairLoad_finite P a b δ hd hg
  let _ : IsFiniteMeasure (guideCDF P δ hd hg).measure :=
    ⟨by rw [guide_measure_unit]; norm_num⟩
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  have hC : Measurable gapSum := by unfold gapSum; fun_prop
  have hC₀ := pairLoad_ae_nonneg P a b δ hd hg
  let Y := fun t : ℝ => ∫ q, (t+gapSum q)⁻¹ ∂μ
  have rel : ∀ᶠ t in 𝓝 x, M*guideWorkJ P t a b/(4*Real.pi) = pairCM M*Y t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have hI := loadPower_integrable μ gapSum hC hC₀ t (show 0<t from ht) 1
    simp only [pow_one] at hI
    have e := static_guide_full_stieltjes P t a b δ (show 0<t from ht).le ha.le hb.le hd hg
    have e' : 8*Real.pi*guideWorkJ P t a b = Y t := by
      rw [e]
      unfold Y μ pairLoadMeasure
      rw [integral_prod _ hI]
      congr 1
      ext q
      apply integral_congr_ae
      filter_upwards with y
      unfold gapSum
      ring_nf
    rw [← e']
    unfold pairCM
    field_simp [Real.pi_ne_zero]
    <;> ring
  have H := loadPower_hasDeriv μ gapSum hC hC₀ x hx 0
  simp only [zero_add, pow_one,Nat.cast_one,neg_mul,one_mul] at H
  have HH : HasDerivAt Y (-(∫ q, ((x+gapSum q)^2)⁻¹ ∂μ)) x := H
  have J := (HH.const_mul (pairCM M)).congr_of_eventuallyEq rel
  simpa only [measuredGuideLoadMoment,mul_neg,neg_mul] using J

theorem actual_guide_positive_gap_derivative (P : Support ℝ) (M x a b δ : ℝ)
    (hM : 0 < M) (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun t => M*guideWorkJ P t a b/(4*Real.pi)) d x :=
  ⟨_,mul_neg_of_neg_of_pos (neg_neg_of_pos (pairCM_pos M hM))
      (measuredGuideLoadMoment_pos P x a b δ hx ha hb hd hg 2),
    actual_guide_positive_gap_derivative_exact P M x a b δ hx ha hb hd hg⟩

theorem actual_guide_positive_gap_second_derivative (P : Support ℝ) (M x a b δ : ℝ)
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    HasDerivAt (deriv (fun t => M*guideWorkJ P t a b/(4*Real.pi)))
      (2*pairCM M*measuredGuideLoadMoment P x a b δ hd hg 3) x := by
  let μ := pairLoadMeasure P a b δ hd hg
  let _ : IsFiniteMeasure μ := pairLoad_finite P a b δ hd hg
  have hC : Measurable gapSum := by unfold gapSum; fun_prop
  have hC₀ := pairLoad_ae_nonneg P a b δ hd hg
  have H := (loadPower_hasDeriv μ gapSum hC hC₀ x hx 1).const_mul (-pairCM M)
  have rel : ∀ᶠ t in 𝓝 x, deriv (fun t => M*guideWorkJ P t a b/(4*Real.pi)) t =
      -pairCM M * (∫ q, ((t+gapSum q)^2)⁻¹ ∂μ) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (actual_guide_positive_gap_derivative_exact P M t a b δ ht ha hb hd hg).deriv
  convert (H.congr_of_eventuallyEq rel) using 1
  simp only [measuredGuideLoadMoment, μ, Nat.reduceAdd, Nat.cast_ofNat]
  ring

theorem actual_pair_inertia_strictConvex (P : Support ℝ) (M a b δ : ℝ)
    (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    StrictConvexOn ℝ (Ioi 0) (fun t => M*guideWorkJ P t a b/(4*Real.pi)) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi (0:ℝ))
  · intro t ht
    exact (actual_guide_positive_gap_derivative_exact P M t a b δ ht ha hb hd hg).continuousAt.continuousWithinAt
  · intro t ht
    change 0 < deriv (deriv (fun t => M*guideWorkJ P t a b/(4*Real.pi))) t
    rw [(actual_guide_positive_gap_second_derivative P M t a b δ ht ha hb hd hg).deriv]
    exact mul_pos (mul_pos (by norm_num) (pairCM_pos M hM))
      (measuredGuideLoadMoment_pos P t a b δ ht ha hb hd hg 3)

/-- Exact finite non-singleton quantum gap readout: the measured mean residual
already requires a strictly positive excess specific turn coefficient. -/
theorem actual_pair_finite_packet_reserve {ι : Type*} (I : Finset ι)
    (P : Support ℝ) (M a b δ τ : ℝ) (w load : ι → ℝ)
    (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2)
    (hW : ∀ i ∈ I, 0 < w i) (hU : ∑ i ∈ I, w i = 1)
    (hL : ∀ i ∈ I, 0 < load i)
    (hspread : ∃ j ∈ I, ∃ k ∈ I, load j ≠ load k)
    (havg : ∑ i ∈ I, w i * (M*guideWorkJ P (load i) a b/(4*Real.pi)) ≤ τ) :
    let F := fun t => M*guideWorkJ P t a b/(4*Real.pi)
    let mean := ∑ i ∈ I, w i * load i
    τ - F mean ≥ (∑ i ∈ I, w i * F (load i)) - F mean ∧
      0 < (∑ i ∈ I, w i * F (load i)) - F mean := by
  have H := (actual_pair_inertia_strictConvex P M a b δ hM ha hb hd hg).map_sum_lt
    hW hU hL hspread
  dsimp
  simp only [smul_eq_mul] at H
  constructor <;> linarith

theorem fixed_charge_cannot_track_interior (P : Support ℝ) (M x a b δ τ : ℝ)
    (hM : 0 < M) (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2)
    (hm : τ = M*guideWorkJ P x a b/(4*Real.pi)) :
    ¬ ∀ᶠ t in 𝓝 x, 0 ≤ τ - M*guideWorkJ P t a b/(4*Real.pi) := by
  intro h
  obtain ⟨d,hd',hf⟩ := actual_guide_positive_gap_derivative P M x a b δ hM hx ha hb hd hg
  let g := fun t => τ - M*guideWorkJ P t a b/(4*Real.pi)
  have hmin : IsLocalMin g x := h.mono fun t ht => by change g x ≤ g t; simpa [g,← hm] using ht
  have zero := hmin.hasDerivAt_eq_zero ((hasDerivAt_const x τ).sub hf)
  linarith

#print axioms actual_guide_positive_gap_derivative_exact
#print axioms actual_guide_positive_gap_second_derivative
#print axioms actual_pair_finite_packet_reserve
#print axioms actual_guide_positive_gap_derivative
#print axioms fixed_charge_cannot_track_interior

end SAQG.Full.Dynamics
