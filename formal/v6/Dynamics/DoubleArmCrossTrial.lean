import Dynamics.DoubleArmCoreRayleigh
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite-guide cross form between the fixed parity trial spaces.
The limiting band changes number by 0 or ±2; the direct physical
cross form therefore vanishes in the limit. -/
noncomputable section
open Matrix Filter Topology
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1500000

theorem trial_dot_disjoint_column (N r : ℕ) (hr : r < N) (s : Finset ℕ) (c : ℕ→ℝ)
    (hs : ∀ k ∈ s,k < N) (h : r∉s) :
    encodeQuietTrial N s c ⬝ᵥ rotatedNaturalState N r=0 := by
  unfold encodeQuietTrial
  rw [sum_dotProduct]
  apply Finset.sum_eq_zero
  intro k hk
  have hn : k≠r := fun e => h (e ▸ hk)
  have hkr : (⟨k,by have := hs k hk; omega⟩ : Fin (N+1))≠⟨r,by omega⟩ := fun e=>hn (congrArg Fin.val e)
  rw [smul_dotProduct,smul_eq_mul]
  unfold rotatedNaturalState
  rw [dite_eq_left (by have := hs k hk; omega : k < N+1),dite_eq_left (by omega : r < N+1),
    rotatedUnitState_distinct_orthogonal N _ _ hkr,mul_zero]

theorem actual_fixed_guide_opposite_band_cross_tendsto_zero
    (P : GuideSupport) (ν L X a b d ħ Ω : ℝ) (s t : Finset ℕ) (c e : ℕ→ℝ)
    (hν : 0 ≤ ν) (hL : 0 ≤ L) (hX : 0 < X) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hg : ∀ i ∈ P.levels,d ≤ i.mass^2)
    (hOpp : ∀ k ∈ t, k ∉ s ∧ (k+2) ∉ s ∧ (k < 2 ∨ (k-2) ∉ s)) :
    Tendsto (fun N : ℕ=>encodeQuietTrial N s c ⬝ᵥ
      (loadHamiltonian P N ν L X a b ħ Ω *ᵥ encodeQuietTrial N t e)) atTop (𝓝 0) := by
  let B := ν*L*quietQuadratic P X a b d hd hg
  let τ := ħ*Ω
  let u := fun N=>encodeQuietTrial N s c
  let v := fun N=>encodeQuietTrial N t e
  let H := fun N=>loadHamiltonian P N ν L X a b ħ Ω
  let T := fun N : ℕ=>∑ k ∈ t,(e k) • limitingQuietOscillatorImage N k B τ
  let δ := fun N : ℕ=>H N *ᵥ v N-T N
  let C := ∑ k ∈ s,(c k)^2
  have ht : Tendsto (fun N : ℕ=>normSq (δ N)) atTop (𝓝 0) :=
    actual_guide_hamiltonian_arbitrary_finite_core_limit P ν L X a b d ħ Ω t e hν hL hX ha hb hd hg
  have hDom : Tendsto (fun N : ℕ=>C*normSq (δ N)) atTop (𝓝 0) := by
    simpa using ht.const_mul C
  have hSq : Tendsto (fun N : ℕ=>(u N⬝ᵥ(H N *ᵥ v N))^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _=>sq_nonneg _) ?_ hDom
    filter_upwards [eventually_ge_atTop (s.sup id+t.sup id+3)] with N hN
    have hs (k : ℕ) (hk : k∈s) : k < N := by
      have h : k ≤ s.sup id := Finset.le_sup (f:=id) hk
      omega
    have ht' (k : ℕ) (hk : k∈t) : k+2 < N := by
      have h : k ≤ t.sup id := Finset.le_sup (f:=id) hk
      omega
    have hZ : u N⬝ᵥT N=0 := by
      unfold T
      rw [dotProduct_sum]
      apply Finset.sum_eq_zero
      intro k hk
      obtain ⟨hMid,hUp,hDown⟩ := hOpp k hk
      have hk' := ht' k hk
      have hM : u N⬝ᵥrotatedNaturalState N k=0 := trial_dot_disjoint_column N k (by omega) s c hs hMid
      have hR : u N⬝ᵥrotatedNaturalState N (k+2)=0 := trial_dot_disjoint_column N (k+2) hk' s c hs hUp
      unfold limitingQuietOscillatorImage
      simp only [dotProduct_smul,dotProduct_add,smul_eq_mul,hM,hR,mul_zero,add_zero]
      rcases hDown with h|h
      · have hF : limitingLeftHopping k*limitingLeftHopping (k-1)=0 := by
          have e : k-1=0 := by omega
          simp [e,limitingLeftHopping]
        rw [hF,mul_zero,zero_mul,mul_zero]
      · have hL' : u N⬝ᵥrotatedNaturalState N (k-2)=0 :=
          trial_dot_disjoint_column N (k-2) (by omega) s c hs h
        rw [hL',mul_zero,mul_zero]
    have hD : u N⬝ᵥδ N=u N⬝ᵥ(H N *ᵥ v N) := by
      unfold δ
      rw [dotProduct_sub,hZ,sub_zero]
    have hNorm : normSq (u N)=C := actual_finite_trial_exact_norm N s c hs
    rw [← hD,← hNorm]
    unfold normSq dotProduct
    simpa only [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u N) (δ N)
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have R := (Real.continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.comp hSq
  simpa [Function.comp_def,Real.norm_eq_abs,Real.sqrt_sq_eq_abs] using R

#print axioms actual_fixed_guide_opposite_band_cross_tendsto_zero
end SAQG.Full.Dynamics.DoubleArm
