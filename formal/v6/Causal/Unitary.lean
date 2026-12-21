import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Causal.Refinement

/-! §12.4–12.5: actual L² unitary from the Fourier multiplier. The Fourier
frequency k is mathlib's cycles/unit convention, so P = 2πℏ k. -/
namespace SAQG.Causal
open MeasureTheory Complex Filter
open scoped Topology
noncomputable section

abbrev Wave := Lp (α:=ℝ) ℂ 2

def phase (ħ t k : ℝ) : ℂ :=
  exp (Complex.ofReal (-t*(2*Real.pi*ħ*k)^2/(2*ħ))*I)

theorem phase_norm (ħ t k : ℝ) : ‖phase ħ t k‖=1 := by
  exact norm_exp_ofReal_mul_I _

theorem phase_add (ħ t u k : ℝ) : phase ħ (t+u) k = phase ħ t k * phase ħ u k := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem phase_zero (ħ k : ℝ) : phase ħ 0 k = 1 := by simp [phase]

theorem phase_measurable (ħ t : ℝ) : Measurable (phase ħ t) := by
  unfold phase
  fun_prop

private theorem phase_mem (ħ t : ℝ) (f : Wave) : MemLp (fun k => phase ħ t k * f k) 2 := by
  have hm := ((phase_measurable ħ t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  apply (memLp_congr_norm hm (Lp.aestronglyMeasurable f) ?_).2 (Lp.memLp f)
  exact Filter.Eventually.of_forall (fun k => by simp [phase_norm])

def fourierStep (ħ t : ℝ) (f : Wave) : Wave :=
  (phase_mem ħ t f).toLp (fun k => phase ħ t k * f k)

theorem fourierStep_ae (ħ t : ℝ) (f : Wave) :
    ⇑(fourierStep ħ t f) =ᵐ[volume] fun k => phase ħ t k * f k :=
  (phase_mem ħ t f).coeFn_toLp

theorem fourierStep_add (ħ t u : ℝ) (f : Wave) :
    fourierStep ħ t (fourierStep ħ u f) = fourierStep ħ (t+u) f := by
  apply Lp.ext
  filter_upwards [fourierStep_ae ħ t (fourierStep ħ u f),fourierStep_ae ħ u f,
    fourierStep_ae ħ (t+u) f] with x ht hu htu
  simp only [ht, hu, htu, phase_add, mul_assoc]

theorem fourierStep_zero (ħ : ℝ) (f : Wave) : fourierStep ħ 0 f=f := by
  apply Lp.ext
  filter_upwards [fourierStep_ae ħ 0 f] with x hx
  simpa using hx

theorem fourierStep_norm (ħ t : ℝ) (f : Wave) : ‖fourierStep ħ t f‖=‖f‖ := by
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [fourierStep_ae ħ t f] with x h
  simp [h,phase_norm]

def fourierStepUnitary (ħ t : ℝ) : Wave ≃ₗᵢ[ℂ] Wave where
  toFun := fourierStep ħ t
  invFun := fourierStep ħ (-t)
  left_inv f := by rw [fourierStep_add, neg_add_cancel, fourierStep_zero]
  right_inv f := by rw [fourierStep_add, add_neg_cancel, fourierStep_zero]
  map_add' f g := by
    apply Lp.ext
    filter_upwards [fourierStep_ae ħ t (f+g), fourierStep_ae ħ t f, fourierStep_ae ħ t g,
      Lp.coeFn_add f g, Lp.coeFn_add (fourierStep ħ t f) (fourierStep ħ t g)] with x h h₁ h₂ h₃ h₄
    rw [h,h₄,h₃]
    change phase ħ t x * (f x + g x) = fourierStep ħ t f x + fourierStep ħ t g x
    rw [h₁,h₂,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [fourierStep_ae ħ t (c • f), fourierStep_ae ħ t f,
      Lp.coeFn_smul c f,Lp.coeFn_smul c (fourierStep ħ t f)] with x h h₂ h₃ h₄
    simp [h,h₂,h₃,h₄,smul_eq_mul,mul_left_comm]
  norm_map' := fourierStep_norm ħ t

def reducedUnitary (ħ t : ℝ) : Wave ≃ₗᵢ[ℂ] Wave :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).trans
    ((fourierStepUnitary ħ t).trans (Lp.fourierTransformₗᵢ ℝ ℂ).symm)

theorem reducedUnitary_semigroup (ħ t u : ℝ) (f : Wave) :
    reducedUnitary ħ t (reducedUnitary ħ u f) = reducedUnitary ħ (t+u) f := by
  change (Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (fourierStep ħ t ((Lp.fourierTransformₗᵢ ℝ ℂ)
       ((Lp.fourierTransformₗᵢ ℝ ℂ).symm (fourierStep ħ u ((Lp.fourierTransformₗᵢ ℝ ℂ) f))))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, fourierStep_add]
  rfl

theorem cut_insertion_unitary (ħ : ℝ) {C a E Z x b y : ℝ}
    (ha : 0<a) (hE : 0<E) (hx : 0<x) (hb : 0<b) (hy : 0<y) (f : Wave) :
    reducedUnitary ħ (refinedInterval C a E Z b y) (reducedUnitary ħ (refinedInterval C a E Z x b) f)
      = reducedUnitary ħ (refinedInterval C a E Z x y) f := by
  rw [reducedUnitary_semigroup, add_comm, refined_adds ha hE hx hb hy]

theorem phase_continuous_in_interval (ħ k : ℝ) :
    Continuous (fun t => phase ħ t k) := by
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

private theorem step_dist_sq (ħ t u : ℝ) (f : Wave) :
    (dist (fourierStep ħ t f) (fourierStep ħ u f))^2 =
    ∫ k, ‖phase ħ t k * f k-phase ħ u k * f k‖^2 := by
  rw [dist_eq_norm, wave_sq_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (fourierStep ħ t f) (fourierStep ħ u f),
    fourierStep_ae ħ t f, fourierStep_ae ħ u f] with k h h₁ h₂
  rw [h]
  change ‖fourierStep ħ t f k-fourierStep ħ u f k‖^2 = _
  rw [h₁,h₂]

/-- Strong, not operator-norm, continuity over all L² data. The dominating
function is four times the integrable density |ψ(k)|². -/
theorem fourierStep_strong (ħ : ℝ) (f : Wave) {t : ℕ → ℝ} {u : ℝ}
    (ht : Tendsto t atTop (𝓝 u)) :
    Tendsto (fun n => fourierStep ħ (t n) f) atTop (𝓝 (fourierStep ħ u f)) := by
  let G := fun n : ℕ => fun k : ℝ => ‖phase ħ (t n) k*f k-phase ħ u k*f k‖^2
  have hm : ∀ i, AEStronglyMeasurable (G i) volume := by
    intro i
    apply AEStronglyMeasurable.pow
    apply AEStronglyMeasurable.norm
    exact ((phase_measurable ħ (t i)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).sub
      ((phase_measurable ħ u).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  have hb : Integrable (fun k => 4*‖f k‖^2) := ((Lp.memLp f : MemLp (fun x => f x) 2 volume).norm.integrable_sq).const_mul 4
  have hbound : ∀ i, ∀ᵐ k ∂volume, ‖G i k‖ ≤ 4*‖f k‖^2 := by
    intro i
    filter_upwards [] with k
    have h := norm_sub_le (phase ħ (t i) k*f k) (phase ħ u k*f k)
    have hn₁ : ‖phase ħ (t i) k*f k‖ = ‖f k‖ := by simp [phase_norm]
    have hn₂ : ‖phase ħ u k*f k‖ = ‖f k‖ := by simp [phase_norm]
    rw [hn₁, hn₂] at h
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (f k),norm_nonneg (phase ħ (t i) k*f k-phase ħ u k*f k)]
  have hlim : ∀ᵐ k ∂volume, Tendsto (fun i => G i k) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [] with k
    have h := (((phase_continuous_in_interval ħ k).continuousAt.tendsto.comp ht).mul_const
      (f k)).sub_const (phase ħ u k * f k)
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
      ← step_dist_sq] at hq
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hq

theorem reducedUnitary_strong (ħ : ℝ) (f : Wave) {t : ℕ → ℝ} {u : ℝ}
    (ht : Tendsto t atTop (𝓝 u)) :
    Tendsto (fun n => reducedUnitary ħ (t n) f) atTop (𝓝 (reducedUnitary ħ u f)) := by
  exact (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.tendsto _ |>.comp
    (fourierStep_strong ħ ((Lp.fourierTransformₗᵢ ℝ ℂ) f) ht)

theorem refine_reducedUnitary (ħ : ℝ) {C a E Z x y : ℝ}
    (ha : 0<a) (hE : 0<E) (hx : 0<x) (hxy : x≤y) (f : Wave)
    (P : ℕ → TimePartition x y)
    (meshes : ∀ δ>0, ∃ N, ∀ n≥N, (P n).fine δ) :
    Tendsto (fun n => reducedUnitary ħ ((P n).total C a E Z) f) atTop
      (𝓝 (reducedUnitary ħ (refinedInterval C a E Z x y) f)) := by
  apply reducedUnitary_strong
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨δ,hδ,hP⟩ := refinement_converges ha hE hx hxy hε
  obtain ⟨N,hN⟩ := meshes δ hδ
  exact ⟨N,fun n hn => by simpa only [Real.dist_eq] using hP (P n) (hN n hn)⟩

#print axioms fourierStepUnitary
#print axioms reducedUnitary_semigroup
#print axioms cut_insertion_unitary
#print axioms refine_reducedUnitary
end
end SAQG.Causal
