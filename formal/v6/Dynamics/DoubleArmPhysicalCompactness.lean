import Dynamics.DoubleArmNumberCompactness
import Dynamics.DoubleArmNumberTail

/-! Compactness of actual finite guide stationary candidates at uniform
energy: there is no arbitrary choice of number components or
postulated tail in this adapter. -/
noncomputable section
open Filter Topology Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1300000

def embeddedPolarizedNumber (N : ℕ) (v : State N) (k : ℕ) : ℝ :=
  if h : k < N+1 then polarizedNumberCoordinates N v ⟨k,h⟩ else 0

theorem actual_polarized_coordinate_norm (N : ℕ) (hN : 0 < N) (v : State N) :
    normSq (polarizedNumberCoordinates N v)=normSq v := by
  let A := polarizedSpinMatrix N
  have H : Aᵀ*A=1 := polarizedSpinMatrix_orthogonal N hN
  have H' : A*Aᵀ=1 := mul_eq_one_comm.mp H
  have E := Matrix.dotProduct_transpose_mulVec Aᵀ v (Aᵀ *ᵥ v)
  rw [Matrix.transpose_transpose,Matrix.mulVec_mulVec,H',Matrix.one_mulVec] at E
  exact E.symm

private theorem embedded_number_prefix_eq (N k : ℕ) (v : State N) :
    (∑ i ∈ Finset.range k, (embeddedPolarizedNumber N v i)^2) =
      ∑ i ∈ (Finset.univ : Finset (Fin (N+1))).filter (fun i=>i.val < k),
        (polarizedNumberCoordinates N v i)^2 := by
  classical
  let K := (Finset.range k).filter (fun i=>i < N+1)
  have hZero : (∑ i ∈ Finset.range k, (embeddedPolarizedNumber N v i)^2) =
      ∑ i ∈ K, (embeddedPolarizedNumber N v i)^2 := by
    unfold K
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _=>?_
    by_cases h : i < N+1 <;> simp [embeddedPolarizedNumber,h]
  rw [hZero]
  symm
  apply Finset.sum_bij (fun i _=>i.val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hi).2,i.isLt⟩
  · intro i hi j hj e
    exact Fin.ext e
  · intro i hi
    have hLt := (Finset.mem_filter.mp hi).2
    have hk := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact ⟨⟨i,hLt⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,rfl⟩
  · intro i hi
    simp [embeddedPolarizedNumber,i.isLt]

theorem actual_finite_guide_bounded_energy_number_compactness
    (P : GuideSupport) (ν L X a b d ħ Ω E : ℝ)
    (v : ∀ N : ℕ,State N)
    (hν : 0 ≤ ν) (hL : 0 ≤ L) (hX : 0 < X)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hħ : 0<ħ) (hΩ : 0<Ω)
    (hg : ∀ j ∈ P.levels,d ≤ j.mass^2)
    (hv : ∀ N, 0 < N→normSq (v N)=1)
    (hE : ∀ N, 0 < N→energy (loadHamiltonian P N ν L X a b ħ Ω) (v N) ≤ E) :
    ∃ u : ℕ→ℝ, ∃ φ : ℕ→ℕ, StrictMono φ ∧
      (∀ k, Tendsto (fun n=>embeddedPolarizedNumber (φ n) (v (φ n)) k) atTop (𝓝 (u k))) ∧
      HasSum (fun k=>(u k)^2) 1 := by
  let w : ℕ→ℕ→ℝ := fun N k=>if N=0 then 0 else embeddedPolarizedNumber N (v N) k
  have ht : 0 < ħ*Ω := mul_pos hħ hΩ
  have hSum (N : ℕ) (hN : 0 < N) :
      (∑ i, (polarizedNumberCoordinates N (v N) i)^2)=1 := by
    simp only [pow_two]
    change normSq (polarizedNumberCoordinates N (v N))=1
    exact (actual_polarized_coordinate_norm N hN (v N)).trans (hv N hN)
  have U (N k : ℕ) : (∑ i ∈ Finset.range k,(w N i)^2) ≤ 1 := by
    by_cases h : N=0
    · simp [w,h]
    · simp only [w,h,if_false,embedded_number_prefix_eq]
      rw [← hSum N (Nat.pos_of_ne_zero h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _=>sq_nonneg _)
  have L (k : ℕ) (hk : 0 < k) : ∀ᶠ N in atTop, 1-(E/(ħ*Ω))/(k:ℝ) ≤ 
      ∑ i ∈ Finset.range k,(w N i)^2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : 0 < N := hN
    have H := actual_finite_polarized_number_tail P N k ν L X a b d ħ Ω E (v N) hN' hk hν hL hX ha hb hd hħ hΩ hg (hE N hN')
    simp only [w,Nat.ne_of_gt hN',if_false,embedded_number_prefix_eq]
    have S := hSum N hN'
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin (N+1) => i.val < k)] at S
    simp only [not_lt] at S
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    have e : (E/(ħ*Ω))/(k:ℝ)=E/(ħ*Ω*(k:ℝ)) := by field_simp [ht.ne',hk'.ne']
    rw [e]
    linarith only [S,H]
  obtain ⟨u,φ,hφ,hw,hu⟩ := number_prefix_normalized_compactness w (E/(ħ*Ω)) U L
  refine ⟨u,φ,hφ,fun k=>(hw k).congr' ?_,hu⟩
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (1:ℕ))] with n hn
  have hne : φ n≠0 := Nat.ne_of_gt hn
  simp [w,hne]

#print axioms actual_polarized_coordinate_norm
#print axioms actual_finite_guide_bounded_energy_number_compactness
end SAQG.Full.Dynamics.DoubleArm
