import Dynamics.DoubleArmSqueezedTrialBridge
import Dynamics.DoubleArmSqueezedTails

/-! Squeezed trial Rayleigh values are obtained by actual finite
number-coordinate truncations, not by an assumption about domains. -/
noncomputable section
open Filter Topology
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1600000

private theorem natural_parity_hopping_upper (σ k : ℕ) (hσ : σ ≤ 1) :
    oscillatorParityWeight (σ:ℝ) k ≤ 2*(k:ℝ)+3 := by
  have hσ' : (σ:ℝ) ≤ 1 := by exact_mod_cast hσ
  unfold oscillatorParityWeight
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
  rw [Real.sq_sqrt (by positivity)]
  rw [pow_two]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem squeezed_finite_parity_rayleigh_tendsto (α B : ℝ) (σ : ℕ)
    (hα : 0 < α) (hB : 0 < B) (hσ : σ ≤ 1) :
    let V := squeezedParityVector (oscillatorEta α B) (σ:ℝ)
    Tendsto (fun k : ℕ=>
      limitingQuietRayleigh B α (parityTrialIndices σ (k+1)) (fun n=>V (n/2)) /
      (∑ n ∈ parityTrialIndices σ (k+1),(V (n/2))^2)) atTop
      (𝓝 (oscillatorExcess α B+(σ:ℝ)*oscillatorGap α B)) := by
  intro V
  let E := oscillatorExcess α B+(σ:ℝ)*oscillatorGap α B
  let W := fun k : ℕ => ((k:ℝ)+1)*V k
  let D := fun k : ℕ => (B/2)*oscillatorParityWeight (σ:ℝ) k*V k*V (k+1)
  let M := fun k : ℕ => ∑ j ∈ Finset.range (k+1),(V j)^2
  have hσ₀ : (σ:ℝ)=0 ∨ (σ:ℝ)=1 := by
    have e : σ=0 ∨ σ=1 := by omega
    rcases e with e|e <;> simp [e]
  have hs : Summable (fun k=>(V k)^2) := squeezed_parity_square_summable α B σ hα hB hσ₀
  have hW : Summable (fun k=>(W k)^2) := by
    unfold W V
    simp only [mul_pow]
    exact squeezed_parity_weighted_square_summable α B σ hα hB hσ₀
  let Mlim := ∑' k,(V k)^2
  have hM : Tendsto M atTop (𝓝 Mlim) := hs.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  have hM₀ : 0 < Mlim := by
    have H : (V 0)^2 ≤ Mlim := by
      simpa [Mlim] using hs.sum_le_tsum ({0}:Finset ℕ) (fun k _=>sq_nonneg _)
    have h0 : 0 < (V 0)^2 := by simp [V,squeezedParityVector]
    exact h0.trans_le H
  have absTendsto (f : ℕ→ℝ) (hf : Summable (fun k=>(f k)^2)) :
      Tendsto (fun k=>|f k|) atTop (𝓝 (0:ℝ)) := by
    have hh := (Real.continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.comp hf.tendsto_atTop_zero
    simpa [Function.comp_def,Real.sqrt_sq_eq_abs] using hh
  have hDnorm : Tendsto (fun k=>|D k|) atTop (𝓝 (0:ℝ)) := by
    have hW₀ := absTendsto W hW
    have hV₀ := (absTendsto V hs).comp (tendsto_add_atTop_nat 1)
    have hBound : Tendsto (fun k : ℕ => (3*B/2)* |W k| * |V (k+1)|) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hW₀.const_mul (3*B/2)).mul hV₀
    refine squeeze_zero (fun _=>abs_nonneg _) (fun k=>?_) hBound
    have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    have hw : 0 ≤ oscillatorParityWeight (σ:ℝ) k := Real.sqrt_nonneg _
    unfold D W
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ B/2),
      abs_of_nonneg hw,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1)]
    calc
      _ ≤ (B/2)*(3*((k:ℝ)+1))* |V k| * |V (k+1)| := by
        gcongr
        exact (natural_parity_hopping_upper σ k hσ).trans (by linarith)
      _ = _ := by ring
  have hD : Tendsto D atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using hDnorm)
  have hEig (k : ℕ) : applyQuadraticParityBand α B σ V k=E*V k :=
    squeezed_explicit_parity_eigen_equation α B σ k hα hB hσ₀
  have hQ (k : ℕ) :
      limitingQuietRayleigh B α (parityTrialIndices σ (k+1)) (fun n=>V (n/2)) =
        E*(M k)-D k := by
    rw [literal_oscillator_parity_trial_form σ (k+1) hσ]
    simpa [M,D] using oscillator_parity_single_cut_boundary α B σ E (k+1) V (by omega) hEig
  have hNorm (k : ℕ) :
      (∑ n ∈ parityTrialIndices σ (k+1),(V (n/2))^2)=M k := by
    unfold parityTrialIndices M
    rw [Finset.sum_image (fun i _ j _ e => show i=j by omega)]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (2*i+σ)/2=i by omega]
  simp_rw [hQ,hNorm]
  have hz := ((hM.const_mul E).sub hD).div hM hM₀.ne'
  change Tendsto (fun k : ℕ=>(E*M k-D k)/M k) atTop (𝓝 ((E*Mlim-0)/Mlim)) at hz
  rw [sub_zero,mul_div_cancel_right₀ _ hM₀.ne'] at hz
  change Tendsto (fun k : ℕ=>(E*M k-D k)/M k) atTop (𝓝 E)
  exact hz

/-- Eventual actual finite ground upper bound at the physical squeezed
oscillator level, from the even finite trial family. -/
theorem actual_fixed_guide_bottom_limsup_barrier
    (P : GuideSupport) (ν L X a b d ħ Ω : ℝ) (E : ℕ→ℝ)
    (hν : 0 ≤ ν) (hL : 0 ≤ L) (hX : 0 < X) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hħ : 0 < ħ) (hΩ : 0 < Ω) (hg : ∀ i ∈ P.levels,d ≤ i.mass^2)
    (hE : ∀ N (v : State N), E N*normSq v ≤ energy (loadHamiltonian P N ν L X a b ħ Ω) v)
    (hB : 0 < ν*L*quietQuadratic P X a b d hd hg)
    (ε : ℝ) (hε : 0 < ε) :
    let B := ν*L*quietQuadratic P X a b d hd hg
    ∀ᶠ N in atTop, E N ≤ oscillatorExcess (ħ*Ω) B+ε := by
  intro B
  let τ := ħ*Ω
  let V := squeezedParityVector (oscillatorEta τ B) 0
  have hτ : 0<τ := mul_pos hħ hΩ
  have H := squeezed_finite_parity_rayleigh_tendsto τ B 0 hτ hB (Nat.zero_le 1)
  have HH : Tendsto (fun k : ℕ =>
      limitingQuietRayleigh B τ (parityTrialIndices 0 (k+1)) (fun n=>V (n/2)) /
      (∑ n ∈ parityTrialIndices 0 (k+1),(V (n/2))^2)) atTop
      (𝓝 (oscillatorExcess τ B)) := by simpa [V] using H
  have hε' : 0 < ε/2 := half_pos hε
  obtain ⟨K,hK⟩ := eventually_atTop.1 (HH.eventually (Iio_mem_nhds
    (lt_add_of_pos_right (oscillatorExcess τ B) hε')))
  let s := parityTrialIndices 0 (K+1)
  let c := fun n=>V (n/2)
  have hZero : 0∈s := by
    unfold s parityTrialIndices
    exact Finset.mem_image.2 ⟨0,Finset.mem_range.mpr (by omega),by norm_num⟩
  have hC : 0<∑ n ∈ s,(c n)^2 :=
    (show 0 < (c 0)^2 by simp [c,V,squeezedParityVector]).trans_le
      (Finset.single_le_sum (fun n _=>sq_nonneg (c n)) hZero)
  have hFixed := actual_ground_eventual_upper_by_quiet_trial P ν L X a b d ħ Ω E s c
    hν hL hX ha hb hd hg hE hC (ε/2) hε'
  have hK' : limitingQuietRayleigh B τ s c/(∑ n∈s,(c n)^2) < oscillatorExcess τ B+ε/2 :=
    hK K le_rfl
  filter_upwards [hFixed] with N hN
  change E N ≤ oscillatorExcess τ B+ε
  linarith only [hN,hK']

#print axioms squeezed_finite_parity_rayleigh_tendsto
#print axioms actual_fixed_guide_bottom_limsup_barrier
end SAQG.Full.Dynamics.DoubleArm
