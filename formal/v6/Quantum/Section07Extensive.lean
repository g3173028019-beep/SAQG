import Quantum.Section07MacroscopicScale

/-! §7.4 fixed nonzero specific-charge error forces extensive work
even when the inertia is at most linear in the true number of guides.
This applies to every normalized state, not just the quiet trial. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators InnerProductSpace
namespace SAQG.Quantum.Section07

private theorem positive_work_threshold (B C δ : ℝ) (hB : 0≤B) (hC : 0≤C) (hδ : 0<δ) :
    let L := min ((δ/(2*(B+1)))^2) (δ/(2*(C+1)))
    0<L ∧ ∀ e : ℝ, 0≤e → δ≤B*Real.sqrt e+C*e → L≤e := by
  dsimp only
  let p := δ/(2*(B+1))
  let q := δ/(2*(C+1))
  have hp : 0<p := by unfold p; positivity
  have hq : 0<q := by unfold q; positivity
  refine ⟨lt_min (sq_pos_of_pos hp) hq,?_⟩
  intro e he hd
  by_contra! hm
  have h1 : e<p^2 := lt_of_lt_of_le hm (min_le_left _ _)
  have h2 : e<q := lt_of_lt_of_le hm (min_le_right _ _)
  have h3 : Real.sqrt e<p := by
    rw [←Real.sqrt_sq hp.le]
    exact Real.sqrt_lt_sqrt he h1
  have h4 : B*Real.sqrt e<δ/2 := by
    have hb0 : B*Real.sqrt e≤B*p := mul_le_mul_of_nonneg_left h3.le hB
    have hpE : (B+1)*p=δ/2 := by
      unfold p
      field_simp [show B+1≠0 by positivity]
    nlinarith only [hb0,hpE,hp]
  have h5 : C*e<δ/2 := by
    have hc0 : C*e≤C*q := mul_le_mul_of_nonneg_left h2.le hC
    have hqE : (C+1)*q=δ/2 := by
      unfold q
      field_simp [show C+1≠0 by positivity]
    nlinarith only [hc0,hqE,hq]
  linarith only [hd,h4,h5]

theorem original_extensive_specific_charge_arithmetic
    (M I I₁ ν Δ σ cK δ ε P k : ℝ)
    (hM : 0<M) (_hI : 0<I) (hI₁ : 0<I₁) (hν : 0<ν) (hΔ : 0<Δ)
    (hσ : 0≤σ) (hK : 0≤cK) (hδ : 0<δ) (hε : 0≤ε)
    (hBoundI : I≤I₁*M) (hDev : δ≤|P/M-k|)
    (hCharge : |P-M*k|≤2*σ*Real.sqrt (M*ε/Δ)+Real.sqrt (2*I*ε)+(cK+1/ν)*ε) :
    let B := 2*σ*Real.sqrt (1/Δ)+Real.sqrt (2*I₁)
    let C := cK+1/ν
    let L := min ((δ/(2*(B+1)))^2) (δ/(2*(C+1)))
    0<L ∧ L*M≤ε := by
  dsimp only
  let B := 2*σ*Real.sqrt (1/Δ)+Real.sqrt (2*I₁)
  let C := cK+1/ν
  let e := ε/M
  have he : 0≤e := div_nonneg hε hM.le
  have heM : e*M=ε := div_mul_cancel₀ ε hM.ne'
  have hP : |P/M-k|=|P-M*k|/M := by
    have hh : P/M-k=(P-M*k)/M := by field_simp [hM.ne']
    rw [hh,abs_div,abs_of_pos hM]
  have hS₁ : Real.sqrt (M*ε/Δ)=M*Real.sqrt (1/Δ)*Real.sqrt e := by
    have hs : M*ε/Δ=M^2*((1/Δ)*e) := by rw [←heM]; ring
    rw [hs,Real.sqrt_mul (sq_nonneg M),Real.sqrt_sq hM.le,
      Real.sqrt_mul (by positivity : 0≤1/Δ),mul_assoc]
  have hS₂ : Real.sqrt (2*I*ε)≤M*Real.sqrt (2*I₁)*Real.sqrt e := by
    have h1 : 2*I*ε≤2*(I₁*M)*ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBoundI (by norm_num)) hε
    calc
      _ ≤ Real.sqrt (2*(I₁*M)*ε) := Real.sqrt_le_sqrt h1
      _ = _ := by
        have h2 : 2*(I₁*M)*ε=M^2*((2*I₁)*e) := by rw [←heM]; ring
        rw [h2,Real.sqrt_mul (sq_nonneg M),Real.sqrt_sq hM.le,
          Real.sqrt_mul (by positivity : 0≤2*I₁),mul_assoc]
  have heB : δ≤B*Real.sqrt e+C*e := by
    rw [hP] at hDev
    have hd : δ*M≤|P-M*k| := (le_div_iff₀ hM).mp hDev
    have hh : δ*M≤(B*Real.sqrt e+C*e)*M := hd.trans (hCharge.trans (by
      rw [hS₁]
      apply (add_le_add (add_le_add le_rfl hS₂) le_rfl).trans_eq
      unfold B C
      rw [←heM]
      ring))
    exact le_of_mul_le_mul_right hh hM
  have hB : 0≤B := by unfold B; positivity
  have hC : 0≤C := add_nonneg hK (by positivity)
  have hL := positive_work_threshold B C δ hB hC hδ
  exact ⟨hL.1,(mul_le_mul_of_nonneg_right (hL.2 e he heB) hM.le).trans_eq heM⟩

variable {N ι : Type*} [Fintype N] [Fintype ι] [DecidableEq N] [DecidableEq ι]

theorem original_actual_fixed_specific_charge_extensive {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (hΔ : 0<Δ) (hσ : 0≤σ) (hK : 0≤cK)
    (E₀ k I I₁ ν Er δ P : ℝ) (hI : 0<I) (hI₁ : 0<I₁)
    (hν : 0<ν) (hδ : 0<δ) (hM : 0<(Fintype.card N:ℝ))
    (hBoundI : I≤I₁*(Fintype.card N:ℝ))
    (hDev : δ≤|P/(Fintype.card N:ℝ)-k|)
    (ψ : CopyWave N ι) (hψ : ‖ψ‖=1) :
    let C₀ := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
    let ε := originalFibreExcess C₀ E₀ P ψ
    let B := 2*σ*Real.sqrt (1/Δ)+Real.sqrt (2*I₁)
    let C := cK+1/ν
    let L := min ((δ/(2*(B+1)))^2) (δ/(2*(C+1)))
    0<L ∧ L*(Fintype.card N:ℝ)≤ε := by
  dsimp only
  have hh := original_actual_fixed_fibre_charge_selection S hΔ hσ hK E₀ k I ν Er P hI hν ψ hψ
  exact original_extensive_specific_charge_arithmetic _ I I₁ ν Δ σ cK δ _ P k hM hI hI₁ hν
    hΔ hσ hK hδ hh.1 hBoundI hDev hh.2

#print axioms original_extensive_specific_charge_arithmetic
#print axioms original_actual_fixed_specific_charge_extensive
end SAQG.Quantum.Section07
