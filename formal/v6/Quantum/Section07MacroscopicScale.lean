import Quantum.Section07Minimum
import Quantum.Section07RailRate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Original §7 cg:asymptotic. Explicit bounds for the actual global
minimum with I=I₁ M^(2/3). The counted rest work remains separately in
the fibre Hamiltonian. Variables s=M^(1/3) keep the inequalities exact. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped BigOperators InnerProductSpace
namespace SAQG.Quantum.Section07
open MatrixClock

def sourceChargeConstant (σ Δ I₁ ν cK C : ℝ) : ℝ :=
  2*σ*Real.sqrt (C/Δ)+Real.sqrt (2*I₁*C)+(cK+1/ν)*C

theorem original_charge_scaling_arithmetic (s I₁ ν Δ σ cK C ε P k : ℝ)
    (hs : 1≤s) (hI : 0<I₁) (hν : 0<ν) (hΔ : 0<Δ)
    (hσ : 0≤σ) (hK : 0≤cK) (hC : 0≤C)
    (hε : ε≤C*s)
    (hsel : |P-s^3*k|≤2*σ*Real.sqrt (s^3*ε/Δ)+
      Real.sqrt (2*(I₁*s^2)*ε)+(cK+1/ν)*ε) :
    |P/s^3-k|≤sourceChargeConstant σ Δ I₁ ν cK C/s := by
  have hs0 : 0<s := zero_lt_one.trans_le hs
  have h2 : s≤s^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hs) hs0.le]
  have h4 : s^3≤s^4 := by
    have h := mul_le_mul_of_nonneg_left hs (show 0≤s^3 by positivity)
    nlinarith only [h]
  have hS₁ : Real.sqrt (s^3*ε/Δ)≤s^2*Real.sqrt (C/Δ) := by
    have hm : s^3*ε/Δ≤s^4*(C/Δ) := by
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε (by positivity)) hΔ.le).trans
      ring_nf
      exact le_rfl
    refine (Real.sqrt_le_sqrt hm).trans_eq ?_
    rw [Real.sqrt_mul (by positivity),show s^4=(s^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg s)]
  have hS₂ : Real.sqrt (2*(I₁*s^2)*ε)≤s^2*Real.sqrt (2*I₁*C) := by
    have hm : 2*(I₁*s^2)*ε≤s^4*(2*I₁*C) :=
      calc
        _ ≤ 2*(I₁*s^2)*(C*s) := mul_le_mul_of_nonneg_left hε (by positivity)
        _ = (2*I₁*C)*s^3 := by ring
        _ ≤ (2*I₁*C)*s^4 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    refine (Real.sqrt_le_sqrt hm).trans_eq ?_
    rw [Real.sqrt_mul (by positivity),show s^4=(s^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg s)]
  have hS₃ : (cK+1/ν)*ε≤(cK+1/ν)*C*s^2 :=
    calc
      _ ≤ (cK+1/ν)*(C*s) := mul_le_mul_of_nonneg_left hε (by positivity)
      _ ≤ (cK+1/ν)*(C*s^2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC) (by positivity)
      _ = _ := by ring
  have hBound : |P-s^3*k|≤sourceChargeConstant σ Δ I₁ ν cK C*s^2 := by
    have hL : 2*σ*Real.sqrt (s^3*ε/Δ)≤2*σ*(s^2*Real.sqrt (C/Δ)) :=
      mul_le_mul_of_nonneg_left hS₁ (mul_nonneg (by norm_num) hσ)
    exact hsel.trans ((add_le_add (add_le_add hL hS₂) hS₃).trans_eq (by
      unfold sourceChargeConstant
      ring))
  have hp3 : 0<s^3 := by positivity
  have hDiv : P/s^3-k=(P-s^3*k)/s^3 := by field_simp [hs0.ne']
  rw [hDiv,abs_div,abs_of_pos hp3]
  calc
    _ ≤ (sourceChargeConstant σ Δ I₁ ν cK C*s^2)/s^3 :=
      div_le_div_of_nonneg_right hBound hp3.le
    _ = _ := by field_simp [hs0.ne']

theorem original_copy_cube_root (M : ℝ) (hM : 1≤M) :
    let s := M^(1/3:ℝ)
    1≤s ∧ s^3=M := by
  dsimp only
  have hM₀ : 0≤M := zero_le_one.trans hM
  refine ⟨Real.one_le_rpow hM (by norm_num),?_⟩
  rw [←Real.rpow_mul_natCast hM₀]
  norm_num

variable {N ι : Type*} [Fintype N] [Fintype ι] [DecidableEq N] [DecidableEq ι]

theorem original_minimizing_actual_copy_scale {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (hΔ : 0<Δ) (hσ : 0≤σ) (hK : 0≤cK)
    (Ω : EuclideanSpace ℂ ι) (hΩ : ‖Ω‖=1) (hE : S.excessEnergy Ω=0)
    (hL : ⟪Ω,S.meanSubtractedLever Ω⟫_ℂ=0)
    (E₀ k I₁ ν Er : ℝ) (hI₁ : 0<I₁) (hν : 0<ν) (hN : 1≤(Fintype.card N:ℝ)) :
    let M : ℝ := Fintype.card N
    let s := M^(1/3:ℝ)
    ∃ P : ℝ, ∃ ψ : CopyWave N ι, ∃ hI : 0<I₁*s^2,
      let C := actualOccupiedGuideClock (N:=N) S E₀ k (I₁*s^2) ν Er hI hν
      let ε := originalFibreExcess C E₀ P ψ
      let B := ‖S.meanSubtractedLever Ω‖^2/(2*I₁)
      ‖ψ‖=1 ∧ (∀ P' (ψ' : CopyWave N ι), ‖ψ'‖=1→ε≤originalFibreExcess C E₀ P' ψ') ∧
      0≤ε ∧ ε≤B*s ∧ |P/M-k|≤sourceChargeConstant σ Δ I₁ ν cK B/s ∧
      Real.sqrt (∑ j,finiteLeverWeights C ψ j*railRate (I₁*s^2) ν
        (P-C.K_hermitian.eigenvalues j)^2)≤Real.sqrt (2*B/I₁)/Real.sqrt s := by
  dsimp only
  let M : ℝ := Fintype.card N
  let s := M^(1/3:ℝ)
  let B := ‖S.meanSubtractedLever Ω‖^2/(2*I₁)
  have hs := (original_copy_cube_root M hN).1
  have hM := (original_copy_cube_root M hN).2
  have hs0 : 0<s := zero_lt_one.trans_le hs
  have hI : 0<I₁*s^2 := mul_pos hI₁ (sq_pos_of_pos hs0)
  let C := actualOccupiedGuideClock (N:=N) S E₀ k (I₁*s^2) ν Er hI hν
  obtain ⟨P,ψ,hψ,hε0,hε,hm⟩ := original_actual_minimum_over_charge_sectors
    (N:=N) S hΔ hσ hK Ω hΩ hE hL E₀ k (I₁*s^2) ν Er hI hν
  let ε := originalFibreExcess C E₀ P ψ
  have hB0 : 0≤B := by unfold B; positivity
  have hεB : ε≤B*s := by
    refine hε.trans_eq ?_
    change M*‖S.meanSubtractedLever Ω‖^2/(2*(I₁*s^2))=B*s
    rw [←hM]
    unfold B
    field_simp [hI₁.ne',hs0.ne']
    ring
  have hsel := (original_actual_fixed_fibre_charge_selection S hΔ hσ hK E₀ k (I₁*s^2) ν Er P
    hI hν ψ hψ).2
  have hP : |P/M-k|≤sourceChargeConstant σ Δ I₁ ν cK B/s := by
    change |P-M*k|≤2*σ*Real.sqrt (M*ε/Δ)+Real.sqrt (2*(I₁*s^2)*ε)+(cK+1/ν)*ε at hsel
    rw [←hM] at hsel ⊢
    exact original_charge_scaling_arithmetic s I₁ ν Δ σ cK B ε P k hs hI₁ hν hΔ hσ hK
      hB0 hεB hsel
  refine ⟨P,ψ,hI,hψ,hm,hε0,hεB,hP,?_⟩
  let T := measuredExpectation (C.railInGuide P).toEuclideanLin ψ
  have hT : T≤ε := by
    have hsplit : ε=(∑ j : N,measuredExpectation (copiedObservable j S.excessEnergy) ψ)+T :=
      original_occupied_guide_excess_split S E₀ k (I₁*s^2) ν Er P hI hν ψ hψ
    rw [hsplit]
    apply le_add_of_nonneg_left
    exact Finset.sum_nonneg fun j _=>by
      let Sj := actualCopiedGroundSlot S hσ j
      exact (mul_nonneg hΔ.le (sq_nonneg _)).trans (original_arbitrary_state_excited_probability Sj ψ).2
  have hr : (∑ j,finiteLeverWeights C ψ j*railRate (I₁*s^2) ν
      (P-C.K_hermitian.eigenvalues j)^2)≤2*T/(I₁*s^2) :=
    original_actual_fibre_rate_sq_le C P ψ
  exact (Real.sqrt_le_sqrt (hr.trans (by
    calc
      2*T/(I₁*s^2) ≤ 2*(B*s)/(I₁*s^2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hT.trans hεB) (by norm_num)) hI.le
      _ = (2*B/I₁)/s := by field_simp [hI₁.ne',hs0.ne']))).trans_eq
    (Real.sqrt_div (by positivity) _)

#print axioms original_charge_scaling_arithmetic
#print axioms original_copy_cube_root
#print axioms original_minimizing_actual_copy_scale
end SAQG.Quantum.Section07
