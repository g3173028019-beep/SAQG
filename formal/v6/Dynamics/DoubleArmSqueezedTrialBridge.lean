import Dynamics.DoubleArmCoreRayleigh
import Dynamics.DoubleArmSqueezedParity

/-! The parity coefficients are literally the coefficients of the
checked original-guide limiting trial form. Finite truncation loses
exactly one boundary term, rather than invoking an operator domain. -/
noncomputable section
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1600000

def parityTrialIndices (σ K : ℕ) : Finset ℕ :=
  (Finset.range K).image (fun k=>2*k+σ)

def clippedParityTrial (K : ℕ) (v : ℕ→ℝ) (k : ℕ) : ℝ :=
  if k < K then v k else 0

private theorem parityTrialCoefficient_exact (σ K k : ℕ) (hσ : σ ≤ 1) (v : ℕ→ℝ) :
    quietTrialCoefficient (parityTrialIndices σ K) (fun n=>v (n/2)) (2*k+σ) =
      clippedParityTrial K v k := by
  have hMem : 2*k+σ ∈ parityTrialIndices σ K ↔ k < K := by
    simp only [parityTrialIndices,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨r,hr,e⟩
      have h : r=k := by omega
      simpa [h] using hr
    · intro hk
      exact ⟨k,hk,rfl⟩
  simp only [quietTrialCoefficient,hMem,clippedParityTrial,show (2*k+σ)/2=k by omega]

private theorem physical_parity_right_hop (σ k : ℕ) :
    limitingPositionHopping (2*k+σ)*limitingPositionHopping (2*k+σ+1) =
      oscillatorParityWeight (σ:ℝ) k/2 := by
  unfold limitingPositionHopping oscillatorParityWeight
  apply (sq_eq_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  push_cast
  ring

private theorem limiting_position_diagonal (n : ℕ) :
    (limitingLeftHopping n)^2+(limitingPositionHopping n)^2=(n:ℝ)+1/2 := by
  cases n with
  | zero =>
      simp only [limitingLeftHopping,if_true,zero_pow (by decide : 2≠0),zero_add,Nat.cast_zero]
      unfold limitingPositionHopping
      rw [Real.sq_sqrt (by positivity)]
      norm_num
  | succ n =>
      simp only [limitingLeftHopping,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
      unfold limitingPositionHopping
      rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Nat.cast_succ]
      ring

private theorem physical_parity_left_hop (σ k : ℕ) (hσ : σ ≤ 1) (hk : 0 < k) :
    limitingLeftHopping (2*k+σ)*limitingLeftHopping (2*k+σ-1) =
      oscillatorParityWeight (σ:ℝ) (k-1)/2 := by
  have h₁ : 2*k+σ≠0 := by omega
  have h₂ : 2*k+σ-1≠0 := by omega
  unfold limitingLeftHopping
  rw [if_neg h₁,if_neg h₂]
  rw [show 2*k+σ-1-1=2*(k-1)+σ by omega,show 2*k+σ-1=2*(k-1)+σ+1 by omega,mul_comm]
  exact physical_parity_right_hop σ (k-1)

private theorem physical_parity_left_vacuum (σ : ℕ) (hσ : σ ≤ 1) :
    limitingLeftHopping σ*limitingLeftHopping (σ-1)=0 := by
  have e : σ-1=0 := by omega
  simp [e,limitingLeftHopping]

theorem literal_oscillator_parity_trial_form (σ K : ℕ) (hσ : σ ≤ 1)
    (α B : ℝ) (v : ℕ→ℝ) :
    limitingQuietRayleigh B α (parityTrialIndices σ K) (fun n=>v (n/2)) =
      ∑ k ∈ Finset.range K, v k*applyQuadraticParityBand α B (σ:ℝ) (clippedParityTrial K v) k := by
  unfold limitingQuietRayleigh parityTrialIndices
  rw [Finset.sum_image (fun i _ j _ e => show i=j by omega)]
  refine Finset.sum_congr rfl fun k hk=>?_
  change v ((2*k+σ)/2)*_ = _
  rw [show (2*k+σ)/2=k by omega,limiting_position_diagonal,physical_parity_right_hop,
    show 2*k+σ+2=2*(k+1)+σ by omega]
  change v k*(_+_+_)=_
  have hCur := parityTrialCoefficient_exact σ K k hσ v
  have hNext := parityTrialCoefficient_exact σ K (k+1) hσ v
  unfold parityTrialIndices at hCur hNext
  rw [hCur,hNext]
  unfold applyQuadraticParityBand
  by_cases h₀ : k=0
  · subst k
    have hL := physical_parity_left_vacuum σ hσ
    simp only [mul_zero,zero_add] at hL ⊢
    rw [hL]
    simp only [mul_zero,zero_mul,zero_add,add_zero,if_true,Nat.cast_zero]
    push_cast
    ring
  · have hk₀ : 0 < k := Nat.pos_of_ne_zero h₀
    have hL := physical_parity_left_hop σ k hσ hk₀
    have hPrev := parityTrialCoefficient_exact σ K (k-1) hσ v
    unfold parityTrialIndices at hPrev
    rw [hL,show 2*k+σ-2=2*(k-1)+σ by omega,hPrev,if_neg h₀]
    push_cast
    ring

/-- Exact finite cutoff error; the same proof is valid in each parity.
The endpoint K is the first omitted coefficient. -/
theorem oscillator_parity_single_cut_boundary (α B σ E : ℝ) (K : ℕ) (v : ℕ→ℝ)
    (hK : 0 < K) (hEigen : ∀ k,applyQuadraticParityBand α B σ v k=E*v k) :
    (∑ k ∈ Finset.range K,v k*applyQuadraticParityBand α B σ (clippedParityTrial K v) k) =
      E*(∑ k ∈ Finset.range K,(v k)^2) -
        (B/2)*oscillatorParityWeight σ (K-1)*v (K-1)*v K := by
  let full := fun k=>v k*applyQuadraticParityBand α B σ v k
  let trunc := fun k=>v k*applyQuadraticParityBand α B σ (clippedParityTrial K v) k
  have hFull : (∑ k ∈ Finset.range K,full k)=E*(∑ k ∈ Finset.range K,(v k)^2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _=>?_
    unfold full
    rw [hEigen]
    ring
  have hDiff : (∑ k ∈ Finset.range K,(full k-trunc k)) =
      (B/2)*oscillatorParityWeight σ (K-1)*v (K-1)*v K := by
    rw [Finset.sum_eq_single (K-1)]
    · have h : K-1<K := by omega
      have hL : K-1-1<K := by omega
      have hR : K-1+1=K := by omega
      unfold full trunc applyQuadraticParityBand clippedParityTrial
      rw [hR,if_pos h,if_pos hL,if_neg (lt_irrefl K)]
      ring
    · intro k hk hne
      have h : k<K := Finset.mem_range.mp hk
      have hL : k-1<K := by omega
      have hR : k+1<K := by omega
      unfold full trunc applyQuadraticParityBand clippedParityTrial
      rw [if_pos h,if_pos hL,if_pos hR,sub_self]
    · simp [Finset.mem_range.mpr (show K-1<K by omega)]
  rw [Finset.sum_sub_distrib,hFull] at hDiff
  change (∑ k ∈ Finset.range K,trunc k)=_
  linarith only [hDiff]

#print axioms literal_oscillator_parity_trial_form
#print axioms oscillator_parity_single_cut_boundary
end SAQG.Full.Dynamics.DoubleArm
