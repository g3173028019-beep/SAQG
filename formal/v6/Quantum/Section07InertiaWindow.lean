import Quantum.Section07MacroscopicScale

/-! The general source inertia window is represented by actual
per-copy noise/rest work and squared-rate bounds of the same
inter-sector minimizing state. No rest work is subtracted physically. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open scoped BigOperators InnerProductSpace Topology
open Filter
namespace SAQG.Quantum.Section07
open MatrixClock

variable {N ι : Type*} [Fintype N] [Fintype ι] [DecidableEq N] [DecidableEq ι]

theorem original_actual_general_inertia_rates {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (hΔ : 0<Δ) (hσ : 0≤σ) (hK : 0≤cK)
    (Ω : EuclideanSpace ℂ ι) (hΩ : ‖Ω‖=1) (hE : S.excessEnergy Ω=0)
    (hL : ⟪Ω,S.meanSubtractedLever Ω⟫_ℂ=0)
    (E₀ k I ν Er R : ℝ) (hI : 0<I) (hν : 0<ν)
    (hM : 0<(Fintype.card N:ℝ)) (hRest : Er≤R*I) :
    let M : ℝ := Fintype.card N
    let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
    ∃ P : ℝ, ∃ ψ : CopyWave N ι,
      let ε := originalFibreExcess C E₀ P ψ
      let σ₀ := ‖S.meanSubtractedLever Ω‖
      ‖ψ‖=1 ∧ (∀ P' (ψ' : CopyWave N ι), ‖ψ'‖=1→ε≤originalFibreExcess C E₀ P' ψ') ∧
      ε/M≤σ₀^2/(2*I) ∧
      Er/M≤R*(I/M) ∧
      (∑ j,finiteLeverWeights C ψ j*railRate I ν (P-C.K_hermitian.eigenvalues j)^2)≤
        (Real.sqrt M/I)^2*σ₀^2 := by
  dsimp only
  let M : ℝ := Fintype.card N
  let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
  let σ₀ := ‖S.meanSubtractedLever Ω‖
  obtain ⟨P,ψ,hψ,_,hB,hm⟩ := original_actual_minimum_over_charge_sectors
    (N:=N) S hΔ hσ hK Ω hΩ hE hL E₀ k I ν Er hI hν
  let ε := originalFibreExcess C E₀ P ψ
  let T := measuredExpectation (C.railInGuide P).toEuclideanLin ψ
  have hh : ε ≤ M*σ₀^2/(2*I) := hB
  have hT : T≤ε := by
    have hsplit : ε=(∑ j : N,measuredExpectation (copiedObservable j S.excessEnergy) ψ)+T :=
      original_occupied_guide_excess_split S E₀ k I ν Er P hI hν ψ hψ
    rw [hsplit]
    apply le_add_of_nonneg_left
    exact Finset.sum_nonneg fun j _=>by
      let Sj := actualCopiedGroundSlot S hσ j
      exact (mul_nonneg hΔ.le (sq_nonneg _)).trans (original_arbitrary_state_excited_probability Sj ψ).2
  have hq : ε/M≤σ₀^2/(2*I) := by
    apply (div_le_iff₀ hM).2
    exact hh.trans_eq (by ring)
  have hr : Er/M≤R*(I/M) := (div_le_div_of_nonneg_right hRest hM.le).trans_eq (by ring)
  refine ⟨P,ψ,hψ,hm,hq,hr,?_⟩
  have hg : (∑ j,finiteLeverWeights C ψ j*railRate I ν (P-C.K_hermitian.eigenvalues j)^2)≤2*T/I :=
    original_actual_fibre_rate_sq_le C P ψ
  exact hg.trans (calc
    _ ≤ 2*(M*σ₀^2/(2*I))/I :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hT.trans hh) (by norm_num)) hI.le
    _ = _ := by rw [div_pow,Real.sq_sqrt hM.le]; field_simp [hI.ne']; ring)

theorem original_inertia_window_limits {α : Type*} {l : Filter α} (M I ε Er rateSq : α→ℝ)
    (σ R : ℝ)
    (hInv : Tendsto (fun t=>(I t)⁻¹) l (𝓝 0))
    (hHigh : Tendsto (fun t=>I t/M t) l (𝓝 0))
    (hLow : Tendsto (fun t=>Real.sqrt (M t)/I t) l (𝓝 0))
    (hε : ∀ᶠ t in l, 0≤ε t/M t ∧ ε t/M t≤σ^2/(2*I t))
    (hEr : ∀ᶠ t in l, 0≤Er t/M t ∧ Er t/M t≤R*(I t/M t))
    (hRate : ∀ᶠ t in l, 0≤rateSq t ∧ rateSq t≤(Real.sqrt (M t)/I t)^2*σ^2) :
    Tendsto (fun t=>ε t/M t) l (𝓝 0) ∧
    Tendsto (fun t=>Er t/M t) l (𝓝 0) ∧ Tendsto rateSq l (𝓝 0) := by
  have h1 : Tendsto (fun t=>σ^2/(2*I t)) l (𝓝 0) := by
    have h := hInv.const_mul (σ^2/2)
    simp only [mul_zero] at h
    exact h.congr (fun t=>by ring)
  have h2 : Tendsto (fun t=>R*(I t/M t)) l (𝓝 0) := by
    simpa only [mul_zero] using hHigh.const_mul R
  have h3 : Tendsto (fun t=>(Real.sqrt (M t)/I t)^2*σ^2) l (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2≠0),zero_mul] using (hLow.pow 2).mul_const (σ^2)
  exact ⟨squeeze_zero' (hε.mono fun _ h=>h.1) (hε.mono fun _ h=>h.2) h1,
    squeeze_zero' (hEr.mono fun _ h=>h.1) (hEr.mono fun _ h=>h.2) h2,
    squeeze_zero' (hRate.mono fun _ h=>h.1) (hRate.mono fun _ h=>h.2) h3⟩

#print axioms original_actual_general_inertia_rates
#print axioms original_inertia_window_limits
end SAQG.Quantum.Section07
