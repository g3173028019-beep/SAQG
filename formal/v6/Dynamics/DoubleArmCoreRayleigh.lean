import Dynamics.DoubleArmActualCoreLimit
import Mathlib.Analysis.Normed.Group.ZeroAtInfty

/-! Transfer of actual finite-guide Rayleigh forms to fixed oscillator
trial cores. The comparison scalar is displayed in number
coordinates: it is not a new physical load or an assumed eigenvalue. -/
noncomputable section
open Matrix Filter Topology
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1600000

def encodeQuietTrial (N : ℕ) (s : Finset ℕ) (c : ℕ→ℝ) : State N :=
  ∑ k ∈ s, (c k) • rotatedNaturalState N k

def quietTrialCoefficient (s : Finset ℕ) (c : ℕ→ℝ) (k : ℕ) : ℝ :=
  if k ∈ s then c k else 0

def limitingQuietRayleigh (B τ : ℝ) (s : Finset ℕ) (c : ℕ→ℝ) : ℝ :=
  ∑ k ∈ s, c k*(
    (B*(limitingLeftHopping k*limitingLeftHopping (k-1)))*quietTrialCoefficient s c (k-2) +
    (B*((limitingLeftHopping k)^2+(limitingPositionHopping k)^2)+τ*(k:ℝ))*quietTrialCoefficient s c k +
    (B*(limitingPositionHopping k*limitingPositionHopping (k+1)))*quietTrialCoefficient s c (k+2))

private theorem rotated_natural_delta (N r k : ℕ) (hr : r < N) (hk : k < N) :
    rotatedNaturalState N r ⬝ᵥ rotatedNaturalState N k = if r=k then 1 else 0 := by
  rw [rotatedNaturalState,rotatedNaturalState,dite_eq_left (by omega : r<N+1),
    dite_eq_left (by omega : k<N+1)]
  by_cases h : r=k
  · subst k
    simp only [if_true]
    exact rotatedUnitState_unit_low N ⟨r,by omega⟩ hr
  · rw [if_neg h]
    refine rotatedUnitState_distinct_orthogonal N _ _ fun H=>h ?_
    exact congrArg Fin.val H

private theorem encode_trial_dot_number (N r : ℕ) (s : Finset ℕ) (c : ℕ→ℝ)
    (hr : r < N) (hs : ∀ k ∈ s,k<N) :
    encodeQuietTrial N s c ⬝ᵥ rotatedNaturalState N r = quietTrialCoefficient s c r := by
  rw [encodeQuietTrial,sum_dotProduct]
  calc
    _ = ∑ k ∈ s, if k=r then c r else 0 := by
      refine Finset.sum_congr rfl fun k hk=>?_
      rw [smul_dotProduct,smul_eq_mul,rotated_natural_delta N k r (hs k hk) hr]
      by_cases h : k=r
      · simp [h]
      · simp [h]
    _ = _ := by simp [quietTrialCoefficient,Finset.sum_ite_eq']

theorem actual_finite_trial_exact_norm (N : ℕ) (s : Finset ℕ) (c : ℕ→ℝ)
    (hs : ∀ k ∈ s,k<N) :
    normSq (encodeQuietTrial N s c) = ∑ k ∈ s,(c k)^2 := by
  unfold normSq
  conv_lhs => arg 2; unfold encodeQuietTrial
  rw [dotProduct_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [dotProduct_smul,smul_eq_mul,encode_trial_dot_number N k s c (hs k hk) hs]
  simp [quietTrialCoefficient,hk,pow_two]

theorem actual_encoded_target_has_literal_oscillator_form (N : ℕ) (B τ : ℝ)
    (s : Finset ℕ) (c : ℕ→ℝ) (hs : ∀ k ∈ s,k+2<N) :
    encodeQuietTrial N s c ⬝ᵥ (∑ k ∈ s, (c k) • limitingQuietOscillatorImage N k B τ) =
      limitingQuietRayleigh B τ s c := by
  rw [dotProduct_sum,limitingQuietRayleigh]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := hs k hk
  rw [dotProduct_smul,smul_eq_mul]
  unfold limitingQuietOscillatorImage
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul]
  rw [encode_trial_dot_number N (k-2) s c (by omega) (fun i hi=>by have := hs i hi; omega),
    encode_trial_dot_number N k s c (by omega) (fun i hi=>by have := hs i hi; omega),
    encode_trial_dot_number N (k+2) s c hk' (fun i hi=>by have := hs i hi; omega)]

theorem actual_finite_guide_trial_rayleigh_limit
    (P : GuideSupport) (ν L X a b d ħ Ω : ℝ) (s : Finset ℕ) (c : ℕ→ℝ)
    (hν : 0≤ν) (hL : 0≤L) (hX : 0<X) (ha : 0<a) (hb : 0<b)
    (hd : 0<d) (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) :
    let B := ν*L*quietQuadratic P X a b d hd hg
    Tendsto (fun N : ℕ=>energy (loadHamiltonian P N ν L X a b ħ Ω)
      (encodeQuietTrial N s c)) atTop (𝓝 (limitingQuietRayleigh B (ħ*Ω) s c)) := by
  intro B
  let q := limitingQuietRayleigh B (ħ*Ω) s c
  let v := fun N : ℕ=>encodeQuietTrial N s c
  let H := fun N : ℕ=>loadHamiltonian P N ν L X a b ħ Ω
  let T := fun N : ℕ=>∑ k ∈ s,(c k) • limitingQuietOscillatorImage N k B (ħ*Ω)
  let dV := fun N : ℕ => H N *ᵥ v N-T N
  let C := ∑ k ∈ s, (c k)^2
  have hC : 0≤C := Finset.sum_nonneg fun i _=>sq_nonneg _
  have hCore : Tendsto (fun N : ℕ=>normSq (dV N)) atTop (𝓝 0) :=
    actual_guide_hamiltonian_arbitrary_finite_core_limit P ν L X a b d ħ Ω s c hν hL hX ha hb hd hg
  have hC' : Tendsto (fun N : ℕ=>C*normSq (dV N)) atTop (𝓝 0) := by
    simpa using hCore.const_mul C
  have hSq : Tendsto (fun N : ℕ=>(energy (H N) (v N)-q)^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _=>sq_nonneg _) ?_ hC'
    filter_upwards [eventually_ge_atTop (s.sup id+3)] with N hN
    have he (k : ℕ) (hk : k∈s) : k+2<N := by
      have H' : k≤s.sup id := Finset.le_sup (f:=id) hk
      omega
    have hNorm : normSq (v N)=C := actual_finite_trial_exact_norm N s c (fun k hk=>by have := he k hk; omega)
    have hT : v N⬝ᵥT N=q := actual_encoded_target_has_literal_oscillator_form N B (ħ*Ω) s c he
    have hD : energy (H N) (v N)-q=(v N)⬝ᵥdV N := by
      unfold energy dV
      rw [dotProduct_sub,hT]
    rw [hD,← hNorm]
    unfold normSq dotProduct
    simpa only [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v N) (dV N)
  have hNormErr : Tendsto (fun N : ℕ=>‖energy (H N) (v N)-q‖) atTop (𝓝 0) := by
    have R := (Real.continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.comp hSq
    simpa [Function.comp_def,Real.norm_eq_abs,Real.sqrt_sq_eq_abs] using R
  exact tendsto_sub_nhds_zero_iff.1 (tendsto_zero_iff_norm_tendsto_zero.2 hNormErr)

/-- Any actual finite variational ground branch is eventually bounded
above by the chosen nonzero limiting oscillator trial core. -/
theorem actual_ground_eventual_upper_by_quiet_trial
    (P : GuideSupport) (ν L X a b d ħ Ω : ℝ) (E : ℕ→ℝ)
    (s : Finset ℕ) (c : ℕ→ℝ)
    (hν : 0≤ν) (hL : 0≤L) (hX : 0<X) (ha : 0<a) (hb : 0<b)
    (hd : 0<d) (hg : ∀ i ∈ P.levels,d ≤ i.mass^2)
    (hE : ∀ N (v : State N), E N*normSq v≤energy (loadHamiltonian P N ν L X a b ħ Ω) v)
    (hC : 0 < ∑ k ∈ s,(c k)^2) (ε : ℝ) (hε : 0<ε) :
    let B := ν*L*quietQuadratic P X a b d hd hg
    ∀ᶠ N in atTop, E N ≤ limitingQuietRayleigh B (ħ*Ω) s c /(∑ k ∈ s,(c k)^2)+ε := by
  intro B
  let C := ∑ k ∈ s,(c k)^2
  have H := (actual_finite_guide_trial_rayleigh_limit P ν L X a b d ħ Ω s c hν hL hX ha hb hd hg).div_const C
  have HU := H.eventually (Iio_mem_nhds (lt_add_of_pos_right (limitingQuietRayleigh B (ħ*Ω) s c/C) hε))
  filter_upwards [HU,eventually_ge_atTop (s.sup id+3)] with N hN hLarge
  have he (k : ℕ) (hk : k ∈ s) : k < N := by
    have H' : k ≤ s.sup id := Finset.le_sup (f:=id) hk
    omega
  have hNorm : normSq (encodeQuietTrial N s c)=C := actual_finite_trial_exact_norm N s c he
  have h := hE N (encodeQuietTrial N s c)
  rw [hNorm] at h
  exact ((le_div_iff₀ hC).2 h).trans (le_of_lt hN)

#print axioms actual_finite_trial_exact_norm
#print axioms actual_encoded_target_has_literal_oscillator_form
#print axioms actual_finite_guide_trial_rayleigh_limit
#print axioms actual_ground_eventual_upper_by_quiet_trial
end SAQG.Full.Dynamics.DoubleArm
