import Dynamics.DoubleArmSqueezedTrialUpper
import Dynamics.DoubleArmCrossTrial
import Dynamics.DoubleArmFiniteFirstUpper
import Dynamics.DoubleArmSpinSymmetry

/-! First excited upper barrier for the original finite Hamiltonian,
via the actual normalized even and odd squeezed cutoff trials. -/
noncomputable section
open Matrix Filter Topology
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 2000000

private theorem parity_trial_norm_positive (α B : ℝ) (σ K : ℕ) (hσ : σ ≤ 1) :
    0<∑ n ∈ parityTrialIndices σ (K+1), (squeezedParityVector (oscillatorEta α B) σ (n/2))^2 := by
  let V := squeezedParityVector (oscillatorEta α B) σ
  have hMem : σ∈parityTrialIndices σ (K+1) := by
    unfold parityTrialIndices
    exact Finset.mem_image.2 ⟨0,Finset.mem_range.mpr (by omega),by norm_num⟩
  have hV : 0 < (V (σ/2))^2 := by rw [show σ/2=0 by omega]; simp [V,squeezedParityVector]
  exact hV.trans_le (Finset.single_le_sum (fun n _=>sq_nonneg (V (n/2))) hMem)

private theorem odd_band_away_from_even (K₀ K₁ k : ℕ)
    (hk : k∈parityTrialIndices 1 (K₁+1)) :
    k∉parityTrialIndices 0 (K₀+1) ∧ (k+2)∉parityTrialIndices 0 (K₀+1) ∧
      (k < 2 ∨ (k-2)∉parityTrialIndices 0 (K₀+1)) := by
  obtain ⟨r,_,hr⟩ := (Finset.mem_image.1 hk)
  refine ⟨?_,?_,?_⟩
  · intro h
    obtain ⟨z,_,hz⟩ := (Finset.mem_image.1 h)
    omega
  · intro h
    obtain ⟨z,_,hz⟩ := (Finset.mem_image.1 h)
    omega
  · by_cases h : k < 2
    · exact Or.inl h
    · right
      intro h
      obtain ⟨z,_,hz⟩ := (Finset.mem_image.1 h)
      omega

private theorem normalized_actual_cutoff_trial_rayleigh_tendsto
    (P : GuideSupport) (ν L X a b d ħ Ω : ℝ) (s : Finset ℕ) (c : ℕ→ℝ)
    (hν : 0 ≤ ν) (hL : 0 ≤ L) (hX : 0 < X) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hg : ∀ i ∈ P.levels,d ≤ i.mass^2) (hC : 0 < ∑ n∈s,(c n)^2) :
    let B := ν*L*quietQuadratic P X a b d hd hg
    let C := ∑ n∈s,(c n)^2
    let q := (Real.sqrt C)⁻¹
    Tendsto (fun N : ℕ=>energy (loadHamiltonian P N ν L X a b ħ Ω) (q • encodeQuietTrial N s c))
      atTop (𝓝 (limitingQuietRayleigh B (ħ*Ω) s c / C)) := by
  intro B C q
  have h := (actual_finite_guide_trial_rayleigh_limit P ν L X a b d ħ Ω s c hν hL hX ha hb hd hg).div_const C
  have hC' : 0≤C := hC.le
  have hq : q^2=C⁻¹ := by unfold q; rw [inv_pow,Real.sq_sqrt hC']
  simpa only [energy_scale,hq,div_eq_inv_mul] using h

theorem actual_fixed_guide_first_limsup_barrier
    (P : GuideSupport) (ν L X a b d ħ Ω : ℝ) (E₁ : ℕ→ℝ) (g : ∀ N : ℕ,State N)
    (hν : 0 ≤ ν) (hL : 0 ≤ L) (hX : 0 < X) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hħ : 0 < ħ) (hΩ : 0 < Ω) (hg : ∀ i ∈ P.levels,d ≤ i.mass^2)
    (hE : ∀ (N : ℕ), 0 < N→∀ (u : State N), g N⬝ᵥu=0→E₁ N*normSq u ≤ energy (loadHamiltonian P N ν L X a b ħ Ω) u)
    (hB : 0 < ν*L*quietQuadratic P X a b d hd hg)
    (ε : ℝ) (hε : 0 < ε) :
    let B := ν*L*quietQuadratic P X a b d hd hg
    ∀ᶠ N in atTop, E₁ N ≤ oscillatorExcess (ħ*Ω) B+oscillatorGap (ħ*Ω) B+ε := by
  intro B
  let τ := ħ*Ω
  let Δ := oscillatorGap τ B
  let E := oscillatorExcess τ B
  have hτ : 0 < τ := mul_pos hħ hΩ
  have hΔ : 0 ≤ Δ := Real.sqrt_nonneg _
  have hp : 0<ε/3 := by positivity
  let V := fun σ : ℕ=>squeezedParityVector (oscillatorEta τ B) σ
  have hRay (σ : ℕ) (hσ : σ ≤ 1) :
      ∃ K : ℕ, limitingQuietRayleigh B τ (parityTrialIndices σ (K+1)) (fun n=>V σ (n/2)) /
        (∑ n∈parityTrialIndices σ (K+1),(V σ (n/2))^2) < E+(σ:ℝ)*Δ+ε/3 := by
    have H := squeezed_finite_parity_rayleigh_tendsto τ B σ hτ hB hσ
    obtain ⟨K,HK⟩ := eventually_atTop.1 (H.eventually (Iio_mem_nhds (lt_add_of_pos_right (E+(σ:ℝ)*Δ) hp)))
    exact ⟨K,HK K le_rfl⟩
  obtain ⟨K₀,hR₀⟩ := hRay 0 (by omega)
  obtain ⟨K₁,hR₁⟩ := hRay 1 (by omega)
  let s := parityTrialIndices 0 (K₀+1)
  let t := parityTrialIndices 1 (K₁+1)
  let c := fun n=>V 0 (n/2)
  let e := fun n=>V 1 (n/2)
  let C₀ := ∑ n∈s,(c n)^2
  let C₁ := ∑ n∈t,(e n)^2
  have hC₀ : 0 < C₀ := parity_trial_norm_positive τ B 0 K₀ (by omega)
  have hC₁ : 0 < C₁ := parity_trial_norm_positive τ B 1 K₁ (by omega)
  let q₀ := (Real.sqrt C₀)⁻¹
  let q₁ := (Real.sqrt C₁)⁻¹
  let v := fun N=>q₀ • encodeQuietTrial N s c
  let w := fun N=>q₁ • encodeQuietTrial N t e
  let H := fun N=>loadHamiltonian P N ν L X a b ħ Ω
  let R₀ := limitingQuietRayleigh B τ s c/C₀
  let R₁ := limitingQuietRayleigh B τ t e/C₁
  have hR₀' : R₀<E+ε/3 := by simpa [R₀,s,c,C₀] using hR₀
  have hR₁' : R₁<E+Δ+ε/3 := by simpa [R₁,t,e,C₁] using hR₁
  have hV := (normalized_actual_cutoff_trial_rayleigh_tendsto P ν L X a b d ħ Ω s c hν hL hX ha hb hd hg hC₀).eventually
    (Iio_mem_nhds (lt_add_of_pos_right R₀ hp))
  have hW := (normalized_actual_cutoff_trial_rayleigh_tendsto P ν L X a b d ħ Ω t e hν hL hX ha hb hd hg hC₁).eventually
    (Iio_mem_nhds (lt_add_of_pos_right R₁ hp))
  have hCE := actual_fixed_guide_opposite_band_cross_tendsto_zero P ν L X a b d ħ Ω s t c e
    hν hL hX ha hb hd hg (odd_band_away_from_even K₀ K₁)
  have hScaled : Tendsto (fun N=>v N⬝ᵥ(H N *ᵥ w N)) atTop (𝓝 0) := by
    have H' := hCE.const_mul (q₀*q₁)
    have hMul (N : ℕ) : v N⬝ᵥ(H N *ᵥ w N)=(q₀*q₁)*
      (encodeQuietTrial N s c⬝ᵥ(H N *ᵥ encodeQuietTrial N t e)) := by
      unfold v w
      rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
      ring
    simpa only [hMul,mul_zero,H] using H'
  have hCross := (tendsto_zero_iff_norm_tendsto_zero.1 hScaled).eventually (Iio_mem_nhds hp)
  filter_upwards [hV,hW,hCross,eventually_ge_atTop (s.sup id+t.sup id+3)] with N hv hw hc hN
  have hs (k : ℕ) (hk : k∈s) : k < N := by
    have H' : k ≤ s.sup id := Finset.le_sup (f:=id) hk
    omega
  have ht (k : ℕ) (hk : k∈t) : k < N := by
    have H' : k ≤ t.sup id := Finset.le_sup (f:=id) hk
    omega
  have hNorm₀ : normSq (v N)=1 := by
    unfold v q₀
    rw [normSq_scale,actual_finite_trial_exact_norm N s c hs,inv_pow,Real.sq_sqrt hC₀.le,inv_mul_cancel₀ hC₀.ne']
  have hNorm₁ : normSq (w N)=1 := by
    unfold w q₁
    rw [normSq_scale,actual_finite_trial_exact_norm N t e ht,inv_pow,Real.sq_sqrt hC₁.le,inv_mul_cancel₀ hC₁.ne']
  have hO : v N⬝ᵥw N=0 := by
    unfold v w
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    have hZ : encodeQuietTrial N s c⬝ᵥencodeQuietTrial N t e=0 := by
      unfold encodeQuietTrial
      change (encodeQuietTrial N s c)⬝ᵥ(∑ k∈t,(e k) • rotatedNaturalState N k)=0
      rw [dotProduct_sum]
      refine Finset.sum_eq_zero fun k hk=>?_
      rw [dotProduct_smul,smul_eq_mul,trial_dot_disjoint_column N k (ht k hk) s c hs
        (odd_band_away_from_even K₀ K₁ k hk).1,mul_zero]
    rw [hZ,mul_zero,mul_zero]
  change energy (H N) (v N) < R₀+ε/3 at hv
  change energy (H N) (w N) < R₁+ε/3 at hw
  change ‖v N⬝ᵥ(H N *ᵥ w N)‖<ε/3 at hc
  rw [Real.norm_eq_abs] at hc
  let A := E+Δ+2*ε/3
  have hU := finite_first_variational_upper_from_two_trials (H N) (g N) (v N) (w N) (E₁ N) A (ε/3)
    (loadHamiltonian_symmetric P N ν L X a b ħ Ω) (hE N (by omega)) hNorm₀ hNorm₁ hO
    (by unfold A; linarith only [hv,hR₀',hΔ]) (by unfold A; linarith only [hw,hR₁'])
    hp.le hc.le
  change E₁ N ≤ E+Δ+ε
  unfold A at hU
  linarith only [hU]

#print axioms actual_fixed_guide_first_limsup_barrier
end SAQG.Full.Dynamics.DoubleArm
