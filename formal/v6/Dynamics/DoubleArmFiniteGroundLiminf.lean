import Dynamics.DoubleArmFiniteSqueezeLower
import Dynamics.DoubleArmCoreScalarLimit

/-! Uniform spectral lower barrier for the original fixed-guide
nonquadratic load. This does not claim a matching upper limit or a
first gap; those require physical trial spaces. -/
noncomputable section
open Filter Topology Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1100000

theorem actual_fixed_guide_bottom_liminf_barrier
    (P : GuideSupport) (ν L X a b d ħ Ω : ℝ) (v : ∀ N : ℕ, State N)
    (hν : 0 ≤ ν) (hL : 0 ≤ L) (hX : 0 < X) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hħ : 0 < ħ) (hΩ : 0 < Ω) (hg : ∀ i ∈ P.levels,d ≤ i.mass^2)
    (hv : ∀ N, 0 < N → normSq (v N)=1) (ε : ℝ) (hε : 0 < ε) :
    let B := ν*L*quietQuadratic P X a b d hd hg
    ∀ᶠ N in atTop, oscillatorExcess (ħ*Ω) B-ε ≤
      energy (loadHamiltonian P N ν L X a b ħ Ω) (v N) := by
  intro B
  let τ := ħ*Ω
  let j : ℕ→ℝ := spinJ
  let Bj : ℕ→ℝ := fun N=>B*(j N/(j N+1))
  let Δ : ℕ→ℝ := fun N=>oscillatorGap τ (Bj N)
  have hτ : 0<τ := mul_pos hħ hΩ
  have hBj : Tendsto Bj atTop (𝓝 B) := by
    simpa [Bj,j] using actual_quadratic_radius_factor_atTop.const_mul B
  have hD : Tendsto Δ atTop (𝓝 (oscillatorGap τ B)) := by
    have hT : Tendsto (fun N=>τ*(τ+2*Bj N)) atTop (𝓝 (τ*(τ+2*B))) :=
      ((tendsto_const_nhds (x:=τ)).add (hBj.const_mul (2:ℝ))).const_mul τ
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp hT)
  have hI : Tendsto (fun N : ℕ=>(j N)⁻¹) atTop (𝓝 0) := by
    have hN : Tendsto (fun N : ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have e (N : ℕ) : (j N)⁻¹=2*(N:ℝ)⁻¹ := by unfold j spinJ; rw [inv_div,div_eq_mul_inv]
    simpa only [e,mul_zero] using hN.const_mul (2:ℝ)
  have hCorr : Tendsto (fun N=> (Δ N)^2/(8*τ*j N)) atTop (𝓝 0) := by
    have hh := (hD.pow 2).mul (hI.const_mul ((8*τ)⁻¹))
    simpa [div_eq_mul_inv,mul_inv,mul_assoc,mul_comm,mul_left_comm] using hh
  have hLow : Tendsto (fun N : ℕ=>oscillatorExcess τ (Bj N)-(Δ N)^2/(8*τ*j N)) atTop
      (𝓝 (oscillatorExcess τ B)) := by
    simpa [oscillatorExcess,Δ] using ((hD.sub_const τ).div_const (2:ℝ)).sub hCorr
  have H := hLow.eventually (Ioi_mem_nhds (sub_lt_self (oscillatorExcess τ B) hε))
  filter_upwards [H,eventually_ge_atTop 1] with N hN hLarge
  have hj : 0 < j N := spinJ_pos hLarge
  have Q := actual_moving_guide_spin_squeeze_lower P N ν L X a b d ħ Ω (v N)
    hLarge hν hL hX ha hb hd hħ hΩ hg
  change (oscillatorExcess τ (Bj N)-(Δ N)^2/(8*τ*j N))*normSq (v N)+
    (Δ N/(2*j N))*normSq (physicalMagneticSqueeze N (oscillatorSqueeze τ (Bj N)) *ᵥ v N) ≤ _ at Q
  rw [hv N hLarge,mul_one] at Q
  have hΔ₀ : 0 ≤ Δ N := Real.sqrt_nonneg _
  have hQ : 0 ≤ (Δ N/(2*j N))*normSq (physicalMagneticSqueeze N (oscillatorSqueeze τ (Bj N)) *ᵥ v N) :=
    mul_nonneg (div_nonneg hΔ₀ (by positivity)) (normSq_nonneg _)
  exact (le_of_lt hN).trans ((le_add_of_nonneg_right hQ).trans Q)

#print axioms actual_fixed_guide_bottom_liminf_barrier
end SAQG.Full.Dynamics.DoubleArm
