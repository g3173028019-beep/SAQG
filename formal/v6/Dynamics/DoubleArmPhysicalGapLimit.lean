import Dynamics.DoubleArmGroundEnergyLimit
import Dynamics.DoubleArmFirstExcitedPhysical
import Dynamics.DoubleArmActualFirstLiminf
import Dynamics.DoubleArmActualFirstUpper

/-! Original fixed-guide stationary ground work and first excitation
spacing in the large-spin limit. Neither a continuum of meters nor
a retarded sideband is assumed or inferred. -/
noncomputable section
open Matrix Filter Topology
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1600000

theorem actual_loaded_guide_stationary_first_spacing_tendsto
    (P : GuideSupport) (ν L X a b d ħ Ω : ℝ)
    (hν : 0 < ν) (hL : 0 < L) (hX : 0 < X) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hħ : 0 < ħ) (hΩ : 0 < Ω) (hg : ∀ i ∈ P.levels,d ≤ i.mass^2) :
    let B := ν*L*quietQuadratic P X a b d hd hg
    ∃ E₀ E₁ : ℕ→ℝ, ∃ g f : ∀ N : ℕ,State N,
      (∀ N,0 < N →
        let H := loadHamiltonian P N ν L X a b ħ Ω
        E₀ N < E₁ N ∧ normSq (g N)=1 ∧ normSq (f N)=1 ∧ g N⬝ᵥf N=0 ∧
        H *ᵥ g N=E₀ N • g N ∧ H *ᵥ f N=E₁ N • f N ∧
        (∀ u,E₀ N*normSq u ≤ energy H u) ∧
        (∀ u,g N⬝ᵥu=0→E₁ N*normSq u ≤ energy H u)) ∧
      Tendsto E₀ atTop (𝓝 (oscillatorExcess (ħ*Ω) B)) ∧
      Tendsto (fun N=>E₁ N-E₀ N) atTop (𝓝 (oscillatorGap (ħ*Ω) B)) := by
  intro B
  let τ := ħ*Ω
  let E := oscillatorExcess τ B
  let Δ := oscillatorGap τ B
  have physical (N : ℕ) :
      let H := loadHamiltonian P N ν L X a b ħ Ω
      ∃ e₀ e₁ : ℝ, ∃ u v : State N, 0 < N→
        e₀<e₁ ∧ normSq u=1 ∧ normSq v=1 ∧ u⬝ᵥv=0 ∧
          H *ᵥ u=e₀ • u ∧ H *ᵥ v=e₁ • v ∧
          (∀ w,e₀*normSq w ≤ energy H w) ∧ (∀ w,u⬝ᵥw=0→e₁*normSq w ≤ energy H w) := by
    intro H
    by_cases hN : 0 < N
    · obtain ⟨e₀,e₁,u,v,hh⟩ := actual_physical_two_lowest P N ν L X a b ħ Ω hN hħ hΩ
      exact ⟨e₀,e₁,u,v,fun _=>hh⟩
    · exact ⟨0,0,0,0,fun hz=>(hN hz).elim⟩
  choose E₀ E₁ g f h using physical
  have hBq := (actual_guide_imbalance_energy_envelope P 1 ν L X a b d (by decide)
    hν.le hL.le hX ha hb hd hg (g 1)).1
  have hB : 0 < B := mul_pos (mul_pos hν hL) hBq
  obtain ⟨E₀',g',h',ht'⟩ := actual_loaded_guide_stationary_ground_work_tendsto
    P ν L X a b d ħ Ω hν hL hX ha hb hd hħ hΩ hg
  have hGroundEq (N : ℕ) (hN : 0 < N) : E₀' N=E₀ N := by
    obtain ⟨_,hg,_,_,hgEig,_,hGMin,_⟩ := h N hN
    obtain ⟨hg',hgEig',hGMin'⟩ := h' N
    have h₁ := hGMin (g' N)
    have h₂ := hGMin' (g N)
    unfold energy at h₁ h₂
    rw [hg',mul_one,hgEig',dotProduct_smul,smul_eq_mul,show g' N⬝ᵥg' N=1 from hg',mul_one] at h₁
    rw [hg,mul_one,hgEig,dotProduct_smul,smul_eq_mul,show g N⬝ᵥg N=1 from hg,mul_one] at h₂
    exact le_antisymm h₂ h₁
  have hE₀ : Tendsto E₀ atTop (𝓝 E) := by
    refine ht'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact hGroundEq N hN
  have hUpper (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ N in atTop,E₁ N ≤ E+Δ+ε :=
    actual_fixed_guide_first_limsup_barrier P ν L X a b d ħ Ω E₁ g
      hν.le hL.le hX ha hb hd hħ hΩ hg (fun N hN=>(h N hN).2.2.2.2.2.2.2) hB ε hε
  let C := max 0 (E+Δ+1)
  have hCap : ∀ᶠ N in atTop,E₁ N ≤ C := (hUpper 1 zero_lt_one).mono fun N hn=>hn.trans (le_max_right _ _)
  have hLower (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ N in atTop,E+Δ-ε ≤ E₁ N :=
    actual_fixed_guide_first_liminf_barrier P ν L X a b d ħ Ω C E₀ E₁ g f
      hν.le hL.le hX ha hb hd hħ hΩ hg
      (fun N hN=>by
        obtain ⟨hE,hg,hf,hOrth,hgEig,hfEig,_,_⟩ := h N hN
        exact ⟨hg,hf,hOrth,hgEig,hfEig,hE.le⟩)
      (le_max_left _ _) hCap ε hε
  have hE₁ : Tendsto E₁ atTop (𝓝 (E+Δ)) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro z hz
      let ε := (E+Δ-z)/2
      have hε : 0<ε := by unfold ε; linarith
      filter_upwards [hLower ε hε] with N H
      unfold ε at H
      linarith only [H,hz]
    · intro z hz
      let ε := (z-(E+Δ))/2
      have hε : 0<ε := by unfold ε; linarith
      filter_upwards [hUpper ε hε] with N H
      unfold ε at H
      linarith only [H,hz]
  refine ⟨E₀,E₁,g,f,h,hE₀,?_⟩
  simpa using hE₁.sub hE₀

#print axioms actual_loaded_guide_stationary_first_spacing_tendsto
end SAQG.Full.Dynamics.DoubleArm
