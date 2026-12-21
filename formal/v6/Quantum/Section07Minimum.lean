import Quantum.Section07OriginalUpper
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-! The actual finite-regulator sector minimum is attained. Large |P|
costs more than a selected normalized trial because the same finite K
spectrum is bounded and the positive rail cost is coercive. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open scoped InnerProductSpace BigOperators Matrix
open Set Matrix
namespace SAQG.Quantum.Section07
open MatrixClock

variable {N ι : Type*} [Fintype N] [Fintype ι] [DecidableEq N] [DecidableEq ι]

theorem original_continuous_fibre_excess (C : ClockSpec (N→ι)) (E₀ : ℝ) :
    Continuous (fun p : ℝ×CopyWave N ι=>originalFibreExcess C E₀ p.1 p.2) := by
  have hact : Continuous (fun p : ℝ×CopyWave N ι => act (C.energy 0 p.1) p.2) :=
    act_continuous _ _ ((C.energy_continuous 0).comp continuous_fst) continuous_snd
  have hi : Continuous (fun p : ℝ×CopyWave N ι => ⟪p.2, act (C.energy 0 p.1) p.2⟫_ℂ) :=
    continuous_snd.inner hact
  exact ((Complex.continuous_re.comp hi).sub continuous_const).sub continuous_const

attribute [local irreducible] originalFibreExcess actualOccupiedGuideClock in
theorem original_actual_minimum_over_charge_sectors {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (hΔ : 0<Δ) (hσ : 0≤σ) (hK : 0≤cK)
    (Ω : EuclideanSpace ℂ ι) (hΩ : ‖Ω‖=1)
    (hE : S.excessEnergy Ω=0) (hL : ⟪Ω,S.meanSubtractedLever Ω⟫_ℂ=0)
    (E₀ k I ν Er : ℝ) (hI : 0<I) (hν : 0<ν) :
    let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
    ∃ P : ℝ, ∃ ψ : CopyWave N ι, ‖ψ‖=1 ∧
      0≤originalFibreExcess C E₀ P ψ ∧
      originalFibreExcess C E₀ P ψ≤(Fintype.card N : ℝ)*‖S.meanSubtractedLever Ω‖^2/(2*I) ∧
      ∀ (P' : ℝ) (ψ' : CopyWave N ι), ‖ψ'‖=1 →
        originalFibreExcess C E₀ P ψ≤originalFibreExcess C E₀ P' ψ' := by
  dsimp only
  let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
  let P₀ := (Fintype.card N : ℝ)*k
  let Ψ : CopyWave N ι := genuineProductWave (fun _ : N=>Ω)
  let ε₀ := originalFibreExcess C E₀ P₀ Ψ
  have hTrial := original_actual_product_trial_upper (N:=N) S Ω hΩ hE hL E₀ k I ν Er hI hν
  have hPos : 0≤ε₀ :=
    (original_actual_fixed_fibre_charge_selection S hΔ hσ hK E₀ k I ν Er P₀ hI hν Ψ hTrial.1).1
  let L := ε₀+1
  have hL0 : 0<L := zero_lt_one.trans_le (le_add_of_nonneg_left hPos)
  let B := ∑ i, |C.K_hermitian.eigenvalues i|
  have hB (i : N→ι) : |C.K_hermitian.eigenvalues i|≤B :=
    Finset.single_le_sum (fun j _=>abs_nonneg (C.K_hermitian.eigenvalues j)) (Finset.mem_univ i)
  let edgeR := Real.sqrt (2*I*L)+L/ν
  let R := |P₀|+B+edgeR+1
  have hB0 : 0≤B := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hR0 : 0≤edgeR := add_nonneg (Real.sqrt_nonneg _) (div_nonneg hL0.le hν.le)
  have hP₀ : |P₀|≤R := by dsimp [R]; linarith only [hB0,hR0]
  let U : Set (ℝ×CopyWave N ι) := Icc (-R) R ×ˢ Metric.sphere 0 1
  have hu : (P₀,Ψ)∈U := ⟨abs_le.mp hP₀,by simpa only [Metric.mem_sphere,dist_zero_right] using hTrial.1⟩
  have hU : IsCompact U := isCompact_Icc.prod (isCompact_sphere _ _)
  obtain ⟨x,hx,hmin⟩ := hU.exists_isMinOn ⟨(P₀,Ψ),hu⟩
    (original_continuous_fibre_excess C E₀).continuousOn
  have hx0 : ‖x.2‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hx.2
  have hxB : originalFibreExcess C E₀ x.1 x.2 ≤ ε₀ := hmin hu
  refine ⟨x.1,x.2,hx0,
    (original_actual_fixed_fibre_charge_selection S hΔ hσ hK E₀ k I ν Er x.1 hI hν x.2 hx0).1,
    hxB.trans hTrial.2,?_⟩
  intro P ψ hψ
  by_cases hp : P∈Icc (-R) R
  · have hp' : ψ ∈ Metric.sphere (0 : CopyWave N ι) 1 := by
      rwa [Metric.mem_sphere,dist_zero_right]
    have hmem : (P,ψ)∈U := ⟨hp,hp'⟩
    exact hmin hmem
  have hP : R < |P| := lt_of_not_ge (fun h=>hp (abs_le.mp h))
  have hmode (i : N→ι) : L≤railCost I ν (P-C.K_hermitian.eigenvalues i) := by
    by_contra! hh
    let D := P-C.K_hermitian.eigenvalues i
    have hDiff : |P|≤|D|+|C.K_hermitian.eigenvalues i| := by
      simpa only [D,sub_add_cancel] using abs_add_le D (C.K_hermitian.eigenvalues i)
    have hCost : |D|≤edgeR :=
      (railCost_abs_residual I ν D hI hν).trans (add_le_add
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh.le (mul_nonneg (by norm_num) hI.le)))
        (div_le_div_of_nonneg_right hh.le hν.le))
    dsimp [R] at hP
    linarith only [hP,hDiff,hCost,hB i,abs_nonneg P₀]
  have hRailB : L≤measuredExpectation (C.railInGuide P).toEuclideanLin ψ := by
    rw [original_actual_rail_expectation]
    have hw : ∑ i,finiteLeverWeights C ψ i=1 := by rw [finite_lever_weights_mass,hψ,one_pow]
    have hi : C.inertia=I := by unfold C actualOccupiedGuideClock; rfl
    have hν' : C.rateCap=ν := by unfold C actualOccupiedGuideClock; rfl
    rw [hi,hν']
    calc
      L = (∑ i,finiteLeverWeights C ψ i*L) := by rw [←Finset.sum_mul,hw,one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hmode i)
        (finite_lever_weights_nonnegative C ψ i))
  have hG : 0≤∑ j : N,measuredExpectation (copiedObservable j S.excessEnergy) ψ :=
    Finset.sum_nonneg fun j _=>by
      let s := actualCopiedGroundSlot S hσ j
      exact (mul_nonneg hΔ.le (sq_nonneg _)).trans (original_arbitrary_state_excited_probability s ψ).2
  apply hxB.trans
  rw [original_occupied_guide_excess_split S E₀ k I ν Er P hI hν ψ hψ]
  exact ((le_add_of_nonneg_right (show 0≤(1:ℝ) from zero_le_one)).trans hRailB).trans
    (le_add_of_nonneg_left hG)

#print axioms original_continuous_fibre_excess
#print axioms original_actual_minimum_over_charge_sectors
end SAQG.Quantum.Section07
