import Dynamics.DoubleArmFiniteGroundLiminf
import Dynamics.DoubleArmSqueezedTrialUpper
import Dynamics.DoubleArmPhysicalGround

/-! Actual ground-work limit for fixed material parameters in the
resolved positive-exchange segment. The first excited level is a
separate two-dimensional min–max problem. -/
noncomputable section
open Filter Topology Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1000000

theorem actual_loaded_guide_stationary_ground_work_tendsto
    (P : GuideSupport) (ν L X a b d ħ Ω : ℝ)
    (hν : 0 < ν) (hL : 0 < L) (hX : 0 < X) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hħ : 0 < ħ) (hΩ : 0 < Ω) (hg : ∀ i ∈ P.levels,d ≤ i.mass^2) :
    let B := ν*L*quietQuadratic P X a b d hd hg
    ∃ E : ℕ→ℝ, ∃ v : ∀ N : ℕ,State N,
      (∀ N, normSq (v N)=1 ∧
        loadHamiltonian P N ν L X a b ħ Ω *ᵥ v N=E N • v N ∧
        ∀ w : State N, E N*normSq w ≤ energy (loadHamiltonian P N ν L X a b ħ Ω) w) ∧
      Tendsto E atTop (𝓝 (oscillatorExcess (ħ*Ω) B)) := by
  intro B
  choose E v hv using (fun N : ℕ=>physical_ground_state P N ν L X a b ħ Ω hħ hΩ)
  have hNorm (N : ℕ) : normSq (v N)=1 := (hv N).1
  have hEig (N : ℕ) : loadHamiltonian P N ν L X a b ħ Ω *ᵥ v N=E N • v N := (hv N).2.2.1
  have hMin (N : ℕ) (w : State N) : E N*normSq w ≤ energy (loadHamiltonian P N ν L X a b ħ Ω) w :=
    (hv N).2.2.2.1 w
  have hValue (N : ℕ) : energy (loadHamiltonian P N ν L X a b ħ Ω) (v N)=E N := by
    unfold energy
    rw [hEig,dotProduct_smul,smul_eq_mul]
    change E N*normSq (v N)=E N
    rw [hNorm,mul_one]
  have hBq := (actual_guide_imbalance_energy_envelope P 1 ν L X a b d
    (by decide) hν.le hL.le hX ha hb hd hg (v 1)).1
  have hB : 0 < B := mul_pos (mul_pos hν hL) hBq
  refine ⟨E,v,fun N=>⟨hNorm N,hEig N,hMin N⟩,tendsto_order.2 ⟨?_,?_⟩⟩
  · intro z hz
    let ε := (oscillatorExcess (ħ*Ω) B-z)/2
    have hε : 0<ε := by unfold ε; linarith
    have h := actual_fixed_guide_bottom_liminf_barrier P ν L X a b d ħ Ω v
      hν.le hL.le hX ha hb hd hħ hΩ hg (fun N _=>hNorm N) ε hε
    filter_upwards [h] with N H
    rw [hValue] at H
    unfold ε at H
    linarith only [H,hz]
  · intro z hz
    let ε := (z-oscillatorExcess (ħ*Ω) B)/2
    have hε : 0<ε := by unfold ε; linarith
    have h := actual_fixed_guide_bottom_limsup_barrier P ν L X a b d ħ Ω E
      hν.le hL.le hX ha hb hd hħ hΩ hg hMin hB ε hε
    filter_upwards [h] with N H
    unfold ε at H
    linarith only [H,hz]

#print axioms actual_loaded_guide_stationary_ground_work_tendsto
end SAQG.Full.Dynamics.DoubleArm
