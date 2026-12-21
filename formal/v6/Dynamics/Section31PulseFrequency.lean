import Dynamics.Section31ActualSettledMass

/-! Strict frequency-order comparison of the same physical mass-readout
weight through the open first window, also when the common load is bare. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedChart
open Set
noncomputable section
set_option maxHeartbeats 750000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_mass_pulse_strict_frequency_on_same_body
    (S : SpectralPort ι) (B : BaseFirstTwo S) (M x a b δ s₁ s₂ : ℝ)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B₀ : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i)
    (hDist : Function.Injective (baseGap S))
    (W₁ : s₁∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X))
    (W₂ : s₂∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X))
    (H : s₁<s₂) :
    let m := lowest S x
    0<settledMassPulse S B s₂ m ∧
      settledMassPulse S B s₂ m<settledMassPulse S B s₁ m ∧ settledMassPulse S B s₁ m<1 := by
  intro m
  let k := x+min a b
  let q := physicalCutProjector S B
  let r := actualMatterSlope S B x
  let f := fun s u=>q (m+(s/4-m)*u)/r
  have k0 : x≤k := by unfold k; linarith [lt_min A B₀]
  have r0 : 0<r := inv_pos.2 (actual_first_chart_data S B x X hv hDist).2.2.2.1
  have C : ContinuousOn (lowest S) (Icc x k) :=
    (lowest_lip_domain S).continuousOn.mono (fun _ T=>X.trans T.1)
  have fromChart (y : ℝ) (Y : y∈Icc m (lowest S k)) :
      ∃ c∈Icc x k, lowest S c=y := intermediate_value_Icc k0 C Y
  have range (s : ℝ) (W : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X))
      (u : ℝ) (U : u∈Icc (0:ℝ) 1) :
      m+(s/4-m)*u∈Icc m (lowest S k) := by
    have V : 0<s/4-m := by linarith [W.1]
    have R := (W.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    unfold k
    exact ⟨by linarith [mul_nonneg V.le U.1],by linarith [mul_le_mul_of_nonneg_left U.2 V.le]⟩
  have cf (s : ℝ) (W : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X)) :
      ContinuousOn (f s) (Icc (0:ℝ) 1) := by
    intro u T
    let l := fun v : ℝ=>m+(s/4-m)*v
    obtain ⟨c,Cc,Ceq⟩ := fromChart (l u) (range s W u T)
    obtain ⟨G',_,D',R',_⟩ := actual_first_chart_data S B c (X.trans Cc.1) hv hDist
    have QU : ContinuousAt q (l u) := by
      rw [←Ceq]
      exact ((chart_slope_hasDerivAt S B.first (lowest S c) G' D'.ne').continuousAt.inv₀ R'.ne')
    have V : ContinuousAt l u := by unfold l; fun_prop
    exact ((QU.comp V).div_const r).continuousWithinAt
  have lt (u : ℝ) (U : u∈Ioo (0:ℝ) 1) : f s₂ u<f s₁ u := by
    obtain ⟨c₁,I₁,E₁⟩ := fromChart _ (range s₁ W₁ u (Ioo_subset_Icc_self U))
    obtain ⟨c₂,I₂,E₂⟩ := fromChart _ (range s₂ W₂ u (Ioo_subset_Icc_self U))
    have E : lowest S c₁<lowest S c₂ := by
      rw [E₁,E₂]
      linarith [mul_pos (sub_pos.2 (show s₁/4<s₂/4 by linarith)) U.1]
    have C₁ : 0≤c₁ := X.trans I₁.1
    have C₂ : 0≤c₂ := X.trans I₂.1
    have CC : c₁<c₂ := by
      by_contra! N
      exact E.not_ge (lowest_monotone S C₂ N)
    have R := actual_matter_slope_strictly_falls S B hv hDist C₁ C₂ CC
    unfold f q
    rw [←E₁,←E₂]
    exact div_lt_div_of_pos_right R r0
  have F₁ := (actual_settled_mass_pair_profile S B M x a b δ s₁ M0 X A B₀ D G hv hDist W₁).2.2.2
  have F₂ := (actual_settled_mass_pair_profile S B M x a b δ s₂ M0 X A B₀ D G hv hDist W₂).2.2.2
  refine ⟨F₂.2.1,?_,F₁.2.2⟩
  rw [F₂.1,F₁.1]
  exact pulse_average_strict_mono_open _ _ (cf s₂ W₂) (cf s₁ W₁) lt

#print axioms original_mass_pulse_strict_frequency_on_same_body
end
end SAQG.Full.Dynamics.Section31
