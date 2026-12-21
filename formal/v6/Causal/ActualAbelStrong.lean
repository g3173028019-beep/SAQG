import Causal.ActualPhysicalFresnel

/-! The regularizing Abel multiplier converges strongly on the actual
entire physical L² space. Pointwise convergence of a complex kernel is
not used as a substitute for strong convergence of the transfer. -/
namespace SAQG.Causal.FacetTransport
open MeasureTheory Complex Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1700000

theorem actual_abel_frequency_norm_le (ħ τ ε k : ℝ) (hε : 0≤ε) :
    ‖actualAbelFrequency ħ τ ε k‖≤1 := by
  unfold actualAbelFrequency
  rw [Complex.norm_exp,Real.exp_le_one_iff,← Complex.ofReal_pow,Complex.mul_re,Complex.neg_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have E : (dampCoefficient ħ τ ε).re=ε := by
    simp only [dampCoefficient,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
  rw [E]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (sq_nonneg _)

private theorem abel_symbol_continuous (ħ τ ε : ℝ) : Continuous (actualAbelFrequency ħ τ ε) := by
  unfold actualAbelFrequency
  fun_prop

private theorem abel_symbol_continuous_reg (ħ τ k : ℝ) : Continuous (fun ε => actualAbelFrequency ħ τ ε k) := by
  have D : Continuous (fun ε : ℝ => dampCoefficient ħ τ ε) :=
    Complex.continuous_ofReal.add continuous_const
  exact Complex.continuous_exp.comp (D.neg.mul continuous_const)

private theorem actual_abel_mem (ħ τ ε : ℝ) (hε : 0≤ε) (f : Wave) :
    MemLp (fun k => actualAbelFrequency ħ τ ε k*f k) 2 := by
  have A := (abel_symbol_continuous ħ τ ε).measurable.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).norm.mono' A ?_
  filter_upwards [] with k
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (actual_abel_frequency_norm_le ħ τ ε k hε)

def actualAbelFourierStep (ħ τ ε : ℝ) (hε : 0≤ε) (f : Wave) : Wave :=
  (actual_abel_mem ħ τ ε hε f).toLp (fun k => actualAbelFrequency ħ τ ε k*f k)

theorem actual_abel_fourier_step_ae (ħ τ ε : ℝ) (hε : 0≤ε) (f : Wave) :
    ⇑(actualAbelFourierStep ħ τ ε hε f) =ᵐ[volume] fun k => actualAbelFrequency ħ τ ε k*f k :=
  (actual_abel_mem ħ τ ε hε f).coeFn_toLp

private theorem abel_L2_norm_sq (f : Wave) : ‖f‖^2 = ∫ k, ‖f k‖^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) f
  rw [MeasureTheory.L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  exact h.symm

private theorem abel_L2_dist_sq (ħ τ ε : ℝ) (hε : 0≤ε) (f : Wave) :
    (dist (actualAbelFourierStep ħ τ ε hε f) (fourierStep ħ τ f))^2 =
      ∫ k, ‖actualAbelFrequency ħ τ ε k*f k-phase ħ τ k*f k‖^2 := by
  rw [dist_eq_norm,abel_L2_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (actualAbelFourierStep ħ τ ε hε f) (fourierStep ħ τ f),
    actual_abel_fourier_step_ae ħ τ ε hε f,fourierStep_ae ħ τ f] with k E A B
  rw [E]
  change ‖actualAbelFourierStep ħ τ ε hε f k-fourierStep ħ τ f k‖^2=_
  rw [A,B]

theorem actual_abel_fourier_step_strong (ħ τ : ℝ) (f : Wave) (ε : ℕ→ℝ)
    (hε : ∀ n, 0≤ε n) (Z : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => actualAbelFourierStep ħ τ (ε n) (hε n) f) atTop (𝓝 (fourierStep ħ τ f)) := by
  let G := fun n : ℕ => fun k : ℝ => ‖actualAbelFrequency ħ τ (ε n) k*f k-phase ħ τ k*f k‖^2
  have hm : ∀ i, AEStronglyMeasurable (G i) volume := by
    intro i
    apply AEStronglyMeasurable.pow
    apply AEStronglyMeasurable.norm
    exact ((abel_symbol_continuous ħ τ (ε i)).measurable.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)).sub
      ((phase_measurable ħ τ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  have hb : Integrable (fun k => 4*‖f k‖^2) :=
    ((Lp.memLp f : MemLp (fun x => f x) 2 volume).norm.integrable_sq).const_mul 4
  have hbound : ∀ i, ∀ᵐ k ∂volume, ‖G i k‖≤4*‖f k‖^2 := by
    intro i
    filter_upwards [] with k
    have h := norm_sub_le (actualAbelFrequency ħ τ (ε i) k*f k) (phase ħ τ k*f k)
    have h₁ : ‖actualAbelFrequency ħ τ (ε i) k*f k‖≤‖f k‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (actual_abel_frequency_norm_le ħ τ (ε i) k (hε i))
    have h₂ : ‖phase ħ τ k*f k‖=‖f k‖ := by simp [phase_norm]
    dsimp only [G]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (f k),norm_nonneg (actualAbelFrequency ħ τ (ε i) k*f k-phase ħ τ k*f k)]
  have hlim : ∀ᵐ k ∂volume, Tendsto (fun i => G i k) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [] with k
    have h := (((abel_symbol_continuous_reg ħ τ k).continuousAt.tendsto.comp Z).mul_const
      (f k)).sub_const (phase ħ τ k*f k)
    simpa [G,actual_abel_zero_frequency_is_spectral_step] using h.norm.pow 2
  have d := tendsto_integral_of_dominated_convergence (fun k => 4*‖f k‖^2) hm hb hbound hlim
  simp only [integral_zero] at d
  apply Metric.tendsto_atTop.2
  intro s hs
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 d (s^2) (sq_pos_of_pos hs)
  refine ⟨N,fun n hn => ?_⟩
  have hq := hN n hn
  change dist (∫ k, G n k) 0<s^2 at hq
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),
    ← abel_L2_dist_sq ħ τ (ε n) (hε n) f] at hq
  exact lt_of_pow_lt_pow_left₀ 2 hs.le hq

def actualRefDampedDressedTransfer (ħ c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (ε : ℝ) (hε : 0≤ε) (f : Wave) : Wave :=
  boundaryPhaseUnitary ħ (actualExitPhase c a hc ψ) (by unfold actualExitPhase; fun_prop)
    ((Lp.fourierTransformₗᵢ ℝ ℂ).symm
      (actualAbelFourierStep ħ (sourceReferenceStep c hc).tau ε hε
        ((Lp.fourierTransformₗᵢ ℝ ℂ)
          (boundaryPhaseUnitary ħ (-actualEntrancePhase c a hc ψ)
            (by unfold actualEntrancePhase; fun_prop) f))))

theorem actual_ref_abel_dressed_strong (ħ c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (f : Wave) (ε : ℕ→ℝ) (hε : ∀ n, 0≤ε n) (Z : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => actualRefDampedDressedTransfer ħ c a hc ψ (ε n) (hε n) f)
      atTop (𝓝 (actualRefDressedUnitary ħ c a hc ψ f)) := by
  let L := boundaryPhaseUnitary ħ (-actualEntrancePhase c a hc ψ) (by unfold actualEntrancePhase; fun_prop)
  let R := boundaryPhaseUnitary ħ (actualExitPhase c a hc ψ) (by unfold actualExitPhase; fun_prop)
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  have A := actual_abel_fourier_step_strong ħ (sourceReferenceStep c hc).tau (F (L f)) ε hε Z
  exact (R.continuous.tendsto _).comp ((F.symm.continuous.tendsto _).comp A)

#print axioms actual_abel_fourier_step_strong
#print axioms actual_ref_abel_dressed_strong
end
end SAQG.Causal.FacetTransport
