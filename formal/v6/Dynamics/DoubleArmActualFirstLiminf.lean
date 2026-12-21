import Dynamics.DoubleArmActualFirstLower
import Dynamics.DoubleArmCoreScalarLimit

/-! The fixed-cut finite first-level lower bound, first sent to large
spin at fixed cut and only then to large cut. No infinite oscillator
operator-domain hypothesis is used. -/
noncomputable section
open Filter Topology Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1800000

theorem actual_fixed_guide_first_liminf_barrier
    (P : GuideSupport) (ν L X a b d ħ Ω C : ℝ) (E₀ E₁ : ℕ→ℝ)
    (g f : ∀ N : ℕ,State N)
    (hν : 0 ≤ ν) (hL : 0 ≤ L) (hX : 0 < X) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hħ : 0 < ħ) (hΩ : 0 < Ω) (hg : ∀ i ∈ P.levels,d ≤ i.mass^2)
    (hPair : ∀ N,0 < N → normSq (g N)=1 ∧ normSq (f N)=1 ∧ g N⬝ᵥf N=0 ∧
      loadHamiltonian P N ν L X a b ħ Ω *ᵥ g N=E₀ N • g N ∧
      loadHamiltonian P N ν L X a b ħ Ω *ᵥ f N=E₁ N • f N ∧ E₀ N ≤ E₁ N)
    (hC₀ : 0 ≤ C) (hCap : ∀ᶠ N in atTop,E₁ N ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    let B := ν*L*quietQuadratic P X a b d hd hg
    ∀ᶠ N in atTop, oscillatorExcess (ħ*Ω) B+oscillatorGap (ħ*Ω) B-ε ≤ E₁ N := by
  intro B
  let τ := ħ*Ω
  let j := fun N : ℕ=>spinJ N
  let Bj := fun N=>B*(j N/(j N+1))
  let Δ := oscillatorGap τ B
  let Δj := fun N=>oscillatorGap τ (Bj N)
  let E := oscillatorExcess τ B
  have hτ : 0 < τ := mul_pos hħ hΩ
  have hΔ : 0 ≤ Δ := Real.sqrt_nonneg _
  have hA : 0 ≤ 2*C/τ := by positivity
  have hD : 0 ≤ 2*Δ*C/(τ*ε) := by positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (2*C/τ+2*Δ*C/(τ*ε))
  let k := ((K+2:ℕ):ℝ)
  have hk : 0 < k := by unfold k; positivity
  have hCast : (K:ℝ) < k := by unfold k; push_cast; linarith
  have hDen : 0<τ*k := mul_pos hτ hk
  have hK₀ : 2*C/τ<k := by linarith only [hK,hCast,hD]
  have hK₁ : 2*Δ*C/(τ*ε) < k := by linarith only [hK,hCast,hA]
  have hTail : C/(τ*k) < 1/2 := by
    apply (div_lt_iff₀ hDen).2
    have H := (div_lt_iff₀ hτ).1 hK₀
    nlinarith only [H]
  have hLoss : Δ*(C/(τ*k))<ε/2 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hDen).2
    have H := (div_lt_iff₀ (mul_pos hτ hε)).1 hK₁
    nlinarith only [H]
  let m := 1-C/(τ*k)
  have hm : 0 < m := by unfold m; linarith only [hTail]
  have hBj : Tendsto Bj atTop (𝓝 B) := by simpa [Bj,j] using actual_quadratic_radius_factor_atTop.const_mul B
  have hΔj : Tendsto Δj atTop (𝓝 Δ) := by
    have H : Tendsto (fun N=>τ*(τ+2*Bj N)) atTop (𝓝 (τ*(τ+2*B))) :=
      ((tendsto_const_nhds (x:=τ)).add (hBj.const_mul (2:ℝ))).const_mul τ
    exact Real.continuous_sqrt.continuousAt.tendsto.comp H
  have hi : Tendsto (fun N : ℕ=>(j N)⁻¹) atTop (𝓝 0) := by
    have hn : Tendsto (fun N : ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have e (N : ℕ) : (j N)⁻¹=2*(N:ℝ)⁻¹ := by unfold j spinJ; rw [inv_div,div_eq_mul_inv]
    simpa only [e,mul_zero] using hn.const_mul (2:ℝ)
  have hCorr : Tendsto (fun N=>(Δj N)^2/(8*τ*j N)) atTop (𝓝 0) := by
    have H := (hΔj.pow 2).mul (hi.const_mul ((8*τ)⁻¹))
    simpa [div_eq_mul_inv,mul_inv,mul_assoc,mul_comm,mul_left_comm] using H
  have hG : Tendsto (fun N=>oscillatorExcess τ (Bj N)-(Δj N)^2/(8*τ*j N)) atTop (𝓝 E) := by
    simpa [oscillatorExcess,Δj,Δ,E] using ((hΔj.sub_const τ).div_const (2:ℝ)).sub hCorr
  have hF : Tendsto (fun N : ℕ=>1-(K:ℝ)/j N) atTop (𝓝 (1:ℝ)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(1:ℝ))).sub (hi.const_mul (K:ℝ))
  let Lb := fun N=>oscillatorExcess τ (Bj N)-(Δj N)^2/(8*τ*j N)+Δj N*(1-(K:ℝ)/j N)*m
  have hLb : Tendsto Lb atTop (𝓝 (E+Δ*m)) := by
    simpa [Lb] using hG.add ((hΔj.mul hF).mul_const m)
  have hGap : E+Δ-ε<E+Δ*m := by
    unfold m
    nlinarith only [hLoss,hε]
  have hEv := hLb.eventually (Ioi_mem_nhds hGap)
  filter_upwards [hEv,hCap,eventually_ge_atTop (2*K+3)] with N hLbN hC hLarge
  have hN : 0 < N := by omega
  have hKN : K+2 ≤ N := by omega
  have hκ : (K:ℝ) < j N := by
    have H : ((2*K+3:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast hLarge
    unfold j spinJ
    push_cast at H
    linarith only [H]
  obtain ⟨hNorm₀,hNorm₁,hOrth,hEig₀,hEig₁,hE⟩ := hPair N hN
  have hFin : Lb N ≤ E₁ N :=
    actual_finite_guide_first_upper_number_cut_lower P N K ν L X a b d ħ Ω (E₀ N) (E₁ N) C
      (g N) (f N) hKN hκ hν hL hX ha hb hd hħ hΩ hg hNorm₀ hNorm₁ hOrth hEig₀ hEig₁ hE hC hm
  exact (le_of_lt hLbN).trans hFin

#print axioms actual_fixed_guide_first_liminf_barrier
end SAQG.Full.Dynamics.DoubleArm
