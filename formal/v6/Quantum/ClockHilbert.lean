import Quantum.RailLegendre
import Causal.Unitary
import Foundation.AreaHilbert
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Analysis.SpecificLimits.Basic

/-! Long manuscript cg:H: the noncompact real charge acts on the physical
momentum L² Hilbert space. This module treats the commuting guide fibres
(e.g. the uniform cylinder), not just a real-valued phase placeholder. -/

open MeasureTheory Complex Filter Set
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 900000
namespace SAQG.Quantum.ClockHilbert

abbrev Wave := SAQG.Causal.Wave

def phase (E : ℝ → ℝ) (t k : ℝ) : ℂ :=
  exp (Complex.ofReal (-t*E k)*I)

theorem phase_norm (E : ℝ → ℝ) (t k : ℝ) : ‖phase E t k‖=1 := by
  exact norm_exp_ofReal_mul_I _

theorem phase_add (E : ℝ → ℝ) (t u k : ℝ) : phase E (t+u) k = phase E t k * phase E u k := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem phase_zero (E : ℝ → ℝ) (k : ℝ) : phase E 0 k = 1 := by simp [phase]

theorem phase_measurable (E : ℝ → ℝ) (hE : Measurable E) (t : ℝ) : Measurable (phase E t) := by
  unfold phase
  fun_prop

private theorem phase_mem (E : ℝ → ℝ) (hE : Measurable E) (t : ℝ) (f : Wave) : MemLp (fun k => phase E t k * f k) 2 := by
  have hm := ((phase_measurable E hE t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  apply (memLp_congr_norm hm (Lp.aestronglyMeasurable f) ?_).2 (Lp.memLp f)
  exact Filter.Eventually.of_forall (fun k => by simp [phase_norm])

def step (E : ℝ → ℝ) (hE : Measurable E) (t : ℝ) (f : Wave) : Wave :=
  (phase_mem E hE t f).toLp (fun k => phase E t k * f k)

theorem step_ae (E : ℝ → ℝ) (hE : Measurable E) (t : ℝ) (f : Wave) :
    ⇑(step E hE t f) =ᵐ[volume] fun k => phase E t k * f k :=
  (phase_mem E hE t f).coeFn_toLp

theorem step_add (E : ℝ → ℝ) (hE : Measurable E) (t u : ℝ) (f : Wave) :
    step E hE t (step E hE u f) = step E hE (t+u) f := by
  apply Lp.ext
  filter_upwards [step_ae E hE t (step E hE u f),step_ae E hE u f,
    step_ae E hE (t+u) f] with x ht hu htu
  simp only [ht, hu, htu, phase_add, mul_assoc]

theorem step_zero (E : ℝ → ℝ) (hE : Measurable E) (f : Wave) : step E hE 0 f=f := by
  apply Lp.ext
  filter_upwards [step_ae E hE 0 f] with x hx
  simpa using hx

theorem step_norm (E : ℝ → ℝ) (hE : Measurable E) (t : ℝ) (f : Wave) : ‖step E hE t f‖=‖f‖ := by
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [step_ae E hE t f] with x h
  simp [h,phase_norm]

def unitary (E : ℝ → ℝ) (hE : Measurable E) (t : ℝ) : Wave ≃ₗᵢ[ℂ] Wave where
  toFun := step E hE t
  invFun := step E hE (-t)
  left_inv f := by rw [step_add, neg_add_cancel, step_zero]
  right_inv f := by rw [step_add, add_neg_cancel, step_zero]
  map_add' f g := by
    apply Lp.ext
    filter_upwards [step_ae E hE t (f+g), step_ae E hE t f, step_ae E hE t g,
      Lp.coeFn_add f g, Lp.coeFn_add (step E hE t f) (step E hE t g)] with x h h₁ h₂ h₃ h₄
    rw [h,h₄,h₃]
    change phase E t x * (f x + g x) = step E hE t f x + step E hE t g x
    rw [h₁,h₂,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [step_ae E hE t (c • f), step_ae E hE t f,
      Lp.coeFn_smul c f,Lp.coeFn_smul c (step E hE t f)] with x h h₂ h₃ h₄
    simp [h,h₂,h₃,h₄,smul_eq_mul,mul_left_comm]
  norm_map' := step_norm E hE t

theorem phase_continuous_in_interval (E : ℝ → ℝ) (k : ℝ) :
    Continuous (fun t => phase E t k) := by
  unfold phase
  fun_prop

private theorem wave_sq_norm (f : Wave) : ‖f‖^2 = ∫ k, ‖f k‖^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) f
  rw [MeasureTheory.L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  exact (by
    rw [← integral_complex_ofReal]
    push_cast
    exact h.symm)

private theorem step_dist_sq (E : ℝ → ℝ) (hE : Measurable E) (t u : ℝ) (f : Wave) :
    (dist (step E hE t f) (step E hE u f))^2 =
    ∫ k, ‖phase E t k * f k-phase E u k * f k‖^2 := by
  rw [dist_eq_norm, wave_sq_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (step E hE t f) (step E hE u f),
    step_ae E hE t f, step_ae E hE u f] with k h h₁ h₂
  rw [h]
  change ‖step E hE t f k-step E hE u f k‖^2 = _
  rw [h₁,h₂]

/-- Strong, not operator-norm, continuity over all L² data. The dominating
function is four times the integrable density |ψ(k)|². -/
theorem step_strong_sequential (E : ℝ → ℝ) (hE : Measurable E) (f : Wave) {t : ℕ → ℝ} {u : ℝ}
    (ht : Tendsto t atTop (𝓝 u)) :
    Tendsto (fun n => step E hE (t n) f) atTop (𝓝 (step E hE u f)) := by
  let G := fun n : ℕ => fun k : ℝ => ‖phase E (t n) k*f k-phase E u k*f k‖^2
  have hm : ∀ i, AEStronglyMeasurable (G i) volume := by
    intro i
    apply AEStronglyMeasurable.pow
    apply AEStronglyMeasurable.norm
    exact ((phase_measurable E hE (t i)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).sub
      ((phase_measurable E hE u).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  have hb : Integrable (fun k => 4*‖f k‖^2) := ((Lp.memLp f : MemLp (fun x => f x) 2 volume).norm.integrable_sq).const_mul 4
  have hbound : ∀ i, ∀ᵐ k ∂volume, ‖G i k‖ ≤ 4*‖f k‖^2 := by
    intro i
    filter_upwards [] with k
    have h := norm_sub_le (phase E (t i) k*f k) (phase E u k*f k)
    have hn₁ : ‖phase E (t i) k*f k‖ = ‖f k‖ := by simp [phase_norm]
    have hn₂ : ‖phase E u k*f k‖ = ‖f k‖ := by simp [phase_norm]
    rw [hn₁, hn₂] at h
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (f k),norm_nonneg (phase E (t i) k*f k-phase E u k*f k)]
  have hlim : ∀ᵐ k ∂volume, Tendsto (fun i => G i k) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [] with k
    have h := (((phase_continuous_in_interval E k).continuousAt.tendsto.comp ht).mul_const
      (f k)).sub_const (phase E u k * f k)
    simpa [G] using h.norm.pow 2
  have d := tendsto_integral_of_dominated_convergence (fun k => 4*‖f k‖^2) hm hb hbound hlim
  simp only [integral_zero] at d
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 d (ε^2) (sq_pos_of_pos hε)
  refine ⟨N,fun n hn => ?_⟩
  have hq := hN n hn
  change dist (∫ k, G n k) 0 < ε^2 at hq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),
      ← step_dist_sq E hE] at hq
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hq



theorem step_strong (E : ℝ → ℝ) (hE : Measurable E) (f : Wave) :
    Continuous (fun t => step E hE t f) := by
  apply continuous_iff_seqContinuous.mpr
  intro t u ht
  exact step_strong_sequential E hE f ht

/-- The operator U'(0) is represented by the following L² multiplication
on its natural square-integrable-vector domain. -/
def generatorPoint (E : ℝ → ℝ) (f : Wave) (k : ℝ) : ℂ :=
  (-I)*(E k:ℂ)*f k

def generator (E : ℝ → ℝ) (f : Wave) (hf : MemLp (generatorPoint E f) 2 volume) : Wave :=
  hf.toLp (generatorPoint E f)

theorem norm_generatorPoint (E : ℝ → ℝ) (f : Wave) (k : ℝ) :
    ‖generatorPoint E f k‖ = |E k| * ‖f k‖ := by
  simp [generatorPoint, Complex.norm_real, Real.norm_eq_abs]

def differencePoint (E : ℝ → ℝ) (f : Wave) (t k : ℝ) : ℂ :=
  t⁻¹ • ((phase E t k-1)*f k)

theorem phase_chord_le (E : ℝ → ℝ) (t k : ℝ) :
    ‖phase E t k-1‖ ≤ |t| * |E k| := by
  unfold phase
  rw [mul_comm _ I, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := Real.abs_sin_le_abs (x := -t*E k/2)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_mul, abs_neg] at h
  linarith only [h]

theorem differencePoint_le (E : ℝ → ℝ) (f : Wave) (t k : ℝ) :
    ‖differencePoint E f t k‖ ≤ ‖generatorPoint E f k‖ := by
  by_cases ht : t = 0
  · simp [ht, differencePoint]
  rw [differencePoint, norm_smul, norm_mul, Real.norm_eq_abs, abs_inv,
    norm_generatorPoint]
  calc
    |t|⁻¹ * (‖phase E t k-1‖*‖f k‖) ≤ |t|⁻¹ * ((|t| * |E k|)*‖f k‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (phase_chord_le E t k) (norm_nonneg _)) (by positivity)
    _ = _ := by
      simp only [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]

theorem phase_derivative_zero (E : ℝ → ℝ) (k : ℝ) :
    HasDerivAt (fun t => phase E t k) ((-I)*(E k:ℂ)) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => -t*E k) (-E k) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).neg.mul_const (E k))
  simpa [phase,mul_comm,mul_left_comm] using ((h₁.ofReal_comp.mul_const I).cexp)

theorem differencePoint_limit (E : ℝ → ℝ) (f : Wave) (k : ℝ) :
    Tendsto (fun t => differencePoint E f t k) (𝓝[≠] 0) (𝓝 (generatorPoint E f k)) := by
  have h := ((phase_derivative_zero E k).mul_const (f k)).tendsto_slope_zero
  simpa [differencePoint, generatorPoint, sub_mul] using h

private theorem slope_dist_sq (E : ℝ → ℝ) (hE : Measurable E) (f : Wave)
    (hf : MemLp (generatorPoint E f) 2 volume) (t : ℝ) :
    (dist (t⁻¹ • (step E hE t f-f)) (generator E f hf))^2 =
      ∫ k, ‖differencePoint E f t k-generatorPoint E f k‖^2 := by
  rw [dist_eq_norm, wave_sq_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (t⁻¹ • (step E hE t f-f)) (generator E f hf),
    Lp.coeFn_smul (t⁻¹ : ℝ) (step E hE t f-f), Lp.coeFn_sub (step E hE t f) f,
    step_ae E hE t f, hf.coeFn_toLp] with k h1 h2 h3 h4 h5
  rw [h1]
  change ‖(t⁻¹ • (step E hE t f-f)) k - generator E f hf k‖^2 = _
  rw [h2]
  change ‖t⁻¹ • ((step E hE t f-f) k) - (hf.toLp _) k‖^2 = _
  rw [h5,h3]
  change ‖t⁻¹ • ((step E hE t f) k-f k) - generatorPoint E f k‖^2 = _
  rw [h4]
  simp [differencePoint,sub_mul]

/-- Strong derivative at 0 on the natural multiplication domain, not
merely in distributions or pointwise in the charge label. -/
theorem step_hasDerivAt (E : ℝ → ℝ) (hE : Measurable E) (f : Wave)
    (hf : MemLp (generatorPoint E f) 2 volume) :
    HasDerivAt (fun t => step E hE t f) (generator E f hf) 0 := by
  let G := fun t : ℝ => fun k : ℝ => ‖differencePoint E f t k-generatorPoint E f k‖^2
  have hm : ∀ᶠ t in 𝓝[≠] (0:ℝ), AEStronglyMeasurable (G t) volume := by
    apply Eventually.of_forall
    intro t
    apply AEStronglyMeasurable.pow
    apply AEStronglyMeasurable.norm
    apply AEStronglyMeasurable.sub _ hf.aestronglyMeasurable
    exact ((((phase_measurable E hE t).sub_const 1).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)).const_smul t⁻¹)
  have hb : Integrable (fun k => 4*‖generatorPoint E f k‖^2) := hf.norm.integrable_sq.const_mul 4
  have hbound : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᵐ k ∂volume,
      ‖G t k‖ ≤ 4*‖generatorPoint E f k‖^2 := by
    apply Eventually.of_forall
    intro t
    apply Eventually.of_forall
    intro k
    have hn := (norm_sub_le (differencePoint E f t k) (generatorPoint E f k)).trans
      (add_le_add_left (differencePoint_le E f t k) _)
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hn, norm_nonneg (generatorPoint E f k),
      norm_nonneg (differencePoint E f t k-generatorPoint E f k)]
  have hlim : ∀ᵐ k ∂volume, Tendsto (fun t => G t k) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
    apply Eventually.of_forall
    intro k
    simpa [G] using ((differencePoint_limit E f k).sub_const (generatorPoint E f k)).norm.pow 2
  have d := tendsto_integral_filter_of_dominated_convergence _
    hm hbound hb hlim
  simp only [integral_zero] at d
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,step_zero]
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 d (ε^2) (sq_pos_of_pos hε)] with t ht
  change dist (∫ k, G t k) 0 < ε^2 at ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),
    ← slope_dist_sq E hE f hf] at ht
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ht

/-- The domain includes states supported almost everywhere in any compact
spectral window, for every continuous dispersion. -/
theorem generator_memLp_of_compact (E : ℝ → ℝ) (hE : Continuous E) (f : Wave)
    (K : Set ℝ) (hK : IsCompact K)
    (hsupp : ∀ᵐ k ∂volume, k ∈ K ∨ f k = 0) :
    MemLp (generatorPoint E f) 2 volume := by
  obtain ⟨C,hC⟩ := hK.bddAbove_image (hE.abs.continuousOn)
  have hm : AEStronglyMeasurable (generatorPoint E f) volume :=
    ((measurable_const.mul hE.measurable.complex_ofReal).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f))
  exact (Lp.memLp f).of_le_mul hm (c := C) (by
  filter_upwards [hsupp] with k hk
  rw [norm_generatorPoint]
  rcases hk with hk | hk
  · exact mul_le_mul_of_nonneg_right (hC ⟨k,hk,rfl⟩) (norm_nonneg _)
  · simp [hk])

theorem differencePoint_ae (E : ℝ → ℝ) (hE : Measurable E) (f : Wave) (t : ℝ) :
    ⇑(t⁻¹ • (step E hE t f-f)) =ᵐ[volume] differencePoint E f t := by
  filter_upwards [Lp.coeFn_smul (t⁻¹ : ℝ) (step E hE t f-f),
      Lp.coeFn_sub (step E hE t f) f,step_ae E hE t f] with k h1 h2 h3
  rw [h1]
  change t⁻¹ • ((step E hE t f-f) k) = _
  rw [h2]
  change t⁻¹ • ((step E hE t f) k-f k) = _
  rw [h3]
  simp [differencePoint,sub_mul]

/-- Converse: an actual strong derivative can only occur on the natural
multiplication domain. Thus domain enlargement is not a formal convention. -/
theorem generator_domain_exact (E : ℝ → ℝ) (hE : Measurable E) (f a : Wave)
    (h : HasDerivAt (fun t => step E hE t f) a 0) :
    ⇑a =ᵐ[volume] generatorPoint E f := by
  let u : ℕ → ℝ := fun n => ((n:ℝ)+1)⁻¹
  have hu : Tendsto u atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [u,one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)), ?_⟩
    apply Eventually.of_forall
    intro n
    simpa [u] using (show (0:ℝ) < (n:ℝ)+1 by positivity).ne'
  let F : ℕ → Wave := fun n => (u n)⁻¹ • (step E hE (u n) f-f)
  have hF : Tendsto F atTop (𝓝 a) := by
    simpa [F,step_zero,Function.comp_def] using (h.tendsto_slope_zero.comp hu)
  obtain ⟨subseq, hsubseq, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hAE : ∀ᵐ k ∂volume, ∀ n, F n k = differencePoint E f (u n) k :=
    ae_all_iff.mpr (fun n => differencePoint_ae E hE f (u n))
  filter_upwards [hs,hAE] with k hsk hk
  have he : Tendsto (fun n => F (subseq n) k) atTop (𝓝 (generatorPoint E f k)) := by
    simp_rw [hk]
    exact (differencePoint_limit E f k).comp (hu.comp hsubseq.tendsto_atTop)
  exact tendsto_nhds_unique hsk he

theorem step_differentiable_iff (E : ℝ → ℝ) (hE : Measurable E) (f : Wave) :
    DifferentiableAt ℝ (fun t => step E hE t f) 0 ↔
      MemLp (generatorPoint E f) 2 volume := by
  constructor
  · intro hf
    exact (memLp_congr_ae (generator_domain_exact E hE f _ hf.hasDerivAt)).mp (Lp.memLp _)
  · intro hf
    exact (step_hasDerivAt E hE f hf).differentiableAt

/-- Real (not skew) Hamiltonian on the natural multiplication domain. -/
def hamiltonian (E : ℝ → ℝ) (f : Wave) (hf : MemLp (generatorPoint E f) 2 volume) : Wave :=
  I • generator E f hf

theorem hamiltonian_ae (E : ℝ → ℝ) (f : Wave) (hf : MemLp (generatorPoint E f) 2 volume) :
    ⇑(hamiltonian E f hf) =ᵐ[volume] fun k => (E k:ℂ)*f k := by
  filter_upwards [Lp.coeFn_smul I (generator E f hf), hf.coeFn_toLp] with k h1 h2
  rw [hamiltonian,h1]
  change I * ((hf.toLp _) k) = _
  rw [h2]
  simp [generatorPoint, ← mul_assoc, ← pow_two]

theorem hamiltonian_symmetric (E : ℝ → ℝ) (f g : Wave)
    (hf : MemLp (generatorPoint E f) 2 volume)
    (hg : MemLp (generatorPoint E g) 2 volume) :
    inner ℂ (hamiltonian E f hf) g = inner ℂ f (hamiltonian E g hg) := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hamiltonian_ae E f hf,hamiltonian_ae E g hg] with k h1 h2
  rw [h1,h2]
  simp [RCLike.inner_apply]
  ring

private theorem shifted_energy_bound (a s : ℝ) (hs : s^2 = 1) :
    1 ≤ ‖(a:ℂ)+(s:ℂ)*I‖ ∧ |a| ≤ ‖(a:ℂ)+(s:ℂ)*I‖ := by
  have h : ‖(a:ℂ)+(s:ℂ)*I‖^2 = a^2+1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [← pow_two,hs]
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
    rw [h]
    nlinarith only [sq_nonneg a]
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
    rw [h,sq_abs]
    linarith

/-- The two resolvents map every L² state into the natural domain and
are genuine inverses of the respective shifted multiplication. -/
theorem hamiltonian_resolvent_surjective (E : ℝ → ℝ) (hE : Measurable E)
    (s : ℝ) (hs : s^2 = 1) (g : Wave) :
    ∃ f : Wave, ∃ hf : MemLp (generatorPoint E f) 2 volume,
      hamiltonian E f hf + ((s:ℂ)*I) • f = g := by
  let m := fun k : ℝ => (E k:ℂ)+(s:ℂ)*I
  have hm : Measurable m := by unfold m; fun_prop
  have hm1 k : 1 ≤ ‖m k‖ := (shifted_energy_bound (E k) s hs).1
  have hmn k : m k ≠ 0 := by
    intro hz
    have hl := hm1 k
    rw [hz,norm_zero] at hl
    norm_num at hl
  let F := fun k : ℝ => (m k)⁻¹*g k
  have hF : MemLp F 2 volume := by
    apply (Lp.memLp g).of_le (hm.inv.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    filter_upwards [] with k
    change ‖(m k)⁻¹*g k‖ ≤ ‖g k‖
    rw [norm_mul, norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀
      (zero_lt_one.trans_le (hm1 k))).2 (hm1 k))
  let f := hF.toLp F
  have hf : MemLp (generatorPoint E f) 2 volume := by
    have hmeas : AEStronglyMeasurable (generatorPoint E f) volume :=
      (measurable_const.mul hE.complex_ofReal).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
    apply (Lp.memLp g).of_le hmeas
    filter_upwards [hF.coeFn_toLp] with k hfk
    rw [norm_generatorPoint]
    change |E k| * ‖f k‖ ≤ ‖g k‖
    rw [hfk]
    change |E k| * ‖(m k)⁻¹*g k‖ ≤ ‖g k‖
    rw [norm_mul,norm_inv,← mul_assoc,← div_eq_mul_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one
      (zero_lt_one.trans_le (hm1 k))).2 (shifted_energy_bound _ _ hs).2)
  refine ⟨f,hf,?_⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (hamiltonian E f hf) (((s:ℂ)*I) • f),
    Lp.coeFn_smul ((s:ℂ)*I) f, hF.coeFn_toLp, hamiltonian_ae E f hf] with k h1 h2 h3 h4
  rw [h1]
  change (hamiltonian E f hf) k + ((((s:ℂ)*I) • f) : Wave) k = _
  rw [h2,h4]
  change (E k:ℂ)*f k+((s:ℂ)*I)*f k = _
  rw [← add_mul]
  change m k*f k = _
  rw [h3]
  change m k*((m k)⁻¹*g k) = _
  rw [← mul_assoc,mul_inv_cancel₀ (hmn k),one_mul]

/-- Graph form of self-adjointness: the Hilbert-adjoint graph has no
proper extension. This uses both resolvents, not a boundedness premise.
Mathlib has no certified unbounded-operator object in this development. -/
theorem hamiltonian_maximal_adjoint (E : ℝ → ℝ) (hE : Measurable E)
    (y z : Wave)
    (h : ∀ x (hx : MemLp (generatorPoint E x) 2 volume),
      inner ℂ (hamiltonian E x hx) y = inner ℂ x z) :
    ∃ hy : MemLp (generatorPoint E y) 2 volume, hamiltonian E y hy = z := by
  obtain ⟨f,hf,hfz⟩ := hamiltonian_resolvent_surjective E hE (-1) (by norm_num) (z-I • y)
  push_cast at hfz
  rw [neg_mul,one_mul,neg_smul,← sub_eq_add_neg] at hfz
  obtain ⟨x,hx,hx'⟩ := hamiltonian_resolvent_surjective E hE 1 (by norm_num) (y-f)
  simp only [Complex.ofReal_one,one_mul] at hx'
  have HE : ∀ x (hx : MemLp (generatorPoint E x) 2 volume),
      inner ℂ (hamiltonian E x hx+I • x) y =
        inner ℂ (hamiltonian E x hx+I • x) f := by
    intro w hw
    rw [inner_add_left,inner_smul_left,inner_add_left,inner_smul_left,
      h w hw,hamiltonian_symmetric E w f hw hf]
    have hh := congrArg (inner ℂ w) hfz
    simp only [inner_sub_right,inner_smul_right] at hh
    rw [show (starRingEnd ℂ) I = -I from Complex.conj_I]
    linear_combination -hh
  have hzero : inner ℂ (y-f) (y-f) = 0 := by
    rw [inner_sub_right]
    have hh := HE x hx
    rw [hx'] at hh
    rw [hh,sub_self]
  have hYF : y = f := sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  subst y
  refine ⟨hf, ?_⟩
  simpa using congrArg (fun a : Wave => a + I • f) hfz

/-- Together with maximality this certifies self-adjointness of the real
continuous multiplication graph in the usual Hilbert-space sense. -/
theorem hamiltonian_domain_dense (E : ℝ → ℝ) (hE : Continuous E) :
    Dense {f : Wave | MemLp (generatorPoint E f) 2 volume} := by
  apply SAQG.Foundation.AreaHilbert.logCore_dense.mono
  intro f hf
  obtain ⟨g,hfg,hg,_⟩ := hf
  apply generator_memLp_of_compact E hE f (tsupport g) hg
  filter_upwards [hfg] with k hk
  by_cases h : k ∈ tsupport g
  · exact Or.inl h
  · right
    change f k = g k at hk
    rw [hk]
    exact image_eq_zero_of_notMem_tsupport h

/-- The clock dispersion is the Legendre energy at P−K; the other
energies and the selected scalar return are the same recorded fibre. -/
structure ClockFibre where
  inertia : ℝ
  rateCap : ℝ
  guideEnergy : ℝ
  restEnergy : ℝ
  lever : ℝ
  inertia_pos : 0 < inertia
  rateCap_pos : 0 < rateCap

def ClockFibre.energy (C : ClockFibre) (omega P : ℝ) : ℝ :=
  C.guideEnergy + C.restEnergy + railCost C.inertia C.rateCap (P-C.lever) - P*omega

theorem ClockFibre.energy_continuous (C : ClockFibre) (omega : ℝ) :
    Continuous (C.energy omega) := by
  unfold ClockFibre.energy railCost
  fun_prop

def ClockFibre.evolution (C : ClockFibre) (omega t : ℝ) : Wave ≃ₗᵢ[ℂ] Wave :=
  unitary (C.energy omega) (C.energy_continuous omega).measurable t

theorem ClockFibre.evolution_strong (C : ClockFibre) (omega : ℝ) (f : Wave) :
    Continuous (fun t => C.evolution omega t f) :=
  step_strong _ (C.energy_continuous omega).measurable f

theorem ClockFibre.evolution_generator (C : ClockFibre) (omega : ℝ) (f : Wave)
    (K : Set ℝ) (hK : IsCompact K)
    (hsupp : ∀ᵐ k ∂volume, k ∈ K ∨ f k = 0) :
    HasDerivAt (fun t => C.evolution omega t f)
      (generator _ f (generator_memLp_of_compact _ (C.energy_continuous omega) f K hK hsupp)) 0 :=
  step_hasDerivAt _ (C.energy_continuous omega).measurable f _

theorem ClockFibre.selected_charge_phase (C : ClockFibre) (omega t P : ℝ) :
    phase (C.energy omega) t P =
      Complex.exp (Complex.I*((P*t*omega:ℝ):ℂ))*phase (C.energy 0) t P := by
  rw [phase,phase,← Complex.exp_add]
  unfold energy
  push_cast
  congr 1
  ring

/-- Ordinary rapidity representation: Mathlib Fourier uses cycles
per unit rapidity, so P=2πk (the paper's units set ℏ=1). -/
def ClockFibre.rapidityEvolution (C : ClockFibre) (omega t : ℝ) : Wave ≃ₗᵢ[ℂ] Wave :=
  let E := fun k : ℝ => C.energy omega (2*Real.pi*k)
  let hE : Measurable E := ((C.energy_continuous omega).comp
    (continuous_const.mul continuous_id)).measurable
  (Lp.fourierTransformₗᵢ ℝ ℂ).trans
    ((unitary E hE t).trans (Lp.fourierTransformₗᵢ ℝ ℂ).symm)

theorem ClockFibre.rapidityEvolution_strong (C : ClockFibre) (omega : ℝ) (f : Wave) :
    Continuous (fun t => C.rapidityEvolution omega t f) := by
  have hE : Measurable (fun k : ℝ => C.energy omega (2*Real.pi*k)) :=
    ((C.energy_continuous omega).comp (continuous_const.mul continuous_id)).measurable
  exact (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.comp
    (step_strong _ hE ((Lp.fourierTransformₗᵢ ℝ ℂ) f))

/-- Motion over duration t and already integrated relative turn θ. The
turn acts on the same conserved momentum, with no new reference energy. -/
def ClockFibre.integratedEvolution (C : ClockFibre) (t theta : ℝ) : Wave ≃ₗᵢ[ℂ] Wave :=
  (C.evolution 0 t).trans (unitary (fun (P : ℝ) => -P) measurable_neg theta)

theorem ClockFibre.integratedEvolution_ae (C : ClockFibre) (t theta : ℝ) (f : Wave) :
    ⇑(C.integratedEvolution t theta f) =ᵐ[volume] fun P =>
      Complex.exp (Complex.I*((P*theta:ℝ):ℂ)) * (phase (C.energy 0) t P*f P) := by
  filter_upwards [step_ae (fun (P : ℝ) => -P) measurable_neg theta (C.evolution 0 t f),
    step_ae (C.energy 0) (C.energy_continuous 0).measurable t f] with P h1 h2
  change (step (fun (P:ℝ) => -P) measurable_neg theta (C.evolution 0 t f)) P = _
  rw [h1]
  change phase (fun P : ℝ => -P) theta P *
    ((step (C.energy 0) (C.energy_continuous 0).measurable t f) P) = _
  rw [h2]
  unfold phase
  push_cast
  congr 2; ring

theorem ClockFibre.integrated_const_eq (C : ClockFibre) (omega t : ℝ) (f : Wave) :
    C.integratedEvolution t (t*omega) f = C.evolution omega t f := by
  apply Lp.ext
  filter_upwards [C.integratedEvolution_ae t (t*omega) f,
    step_ae (C.energy omega) (C.energy_continuous omega).measurable t f] with P h1 h2
  rw [h1]
  change _ = (step (C.energy omega) (C.energy_continuous omega).measurable t f) P
  rw [h2, C.selected_charge_phase omega t P, mul_assoc, mul_assoc P t omega]

#print axioms unitary
#print axioms step_strong
#print axioms step_hasDerivAt
#print axioms step_differentiable_iff
#print axioms hamiltonian_maximal_adjoint
#print axioms hamiltonian_domain_dense
#print axioms ClockFibre.rapidityEvolution_strong
#print axioms ClockFibre.integrated_const_eq
#print axioms generator_memLp_of_compact
#print axioms ClockFibre.evolution_generator
#print axioms ClockFibre.selected_charge_phase
end SAQG.Quantum.ClockHilbert
