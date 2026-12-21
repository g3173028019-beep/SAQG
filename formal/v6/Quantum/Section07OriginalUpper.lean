import Quantum.Section07OriginalFibre

/-! §7 cg:upper. Construct the actual finite tensor product ground
trial at calibrated charge. Its rail excess is bounded using its
actual spectral mismatch and orthogonal copied fluctuations. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace BigOperators Matrix
open Matrix Set
namespace SAQG.Quantum.Section07

variable {N ι : Type*} [Fintype N] [Fintype ι] [DecidableEq N] [DecidableEq ι]

theorem original_actual_product_trial_upper {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (Ω : EuclideanSpace ℂ ι) (hΩ : ‖Ω‖=1)
    (hE : S.excessEnergy Ω=0) (hL : ⟪Ω,S.meanSubtractedLever Ω⟫_ℂ=0)
    (E₀ k I ν Er : ℝ) (hI : 0<I) (hν : 0<ν) :
    let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
    let P := (Fintype.card N : ℝ)*k
    let Ψ := genuineProductWave (fun _ : N=>Ω)
    ‖Ψ‖=1 ∧ originalFibreExcess C E₀ P Ψ≤
      (Fintype.card N : ℝ)*‖S.meanSubtractedLever Ω‖^2/(2*I) := by
  dsimp only
  let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
  let P := (Fintype.card N : ℝ)*k
  let Ψ : CopyWave N ι := genuineProductWave (fun _ : N=>Ω)
  let L := S.meanSubtractedLever
  have hΨ : ‖Ψ‖=1 := original_product_ground_unit Ω hΩ
  have hKg : ‖(P:ℂ) • Ψ-C.K.toEuclideanLin Ψ‖^2=(Fintype.card N : ℝ)*‖L Ω‖^2 := by
    have h : (P:ℂ) • Ψ-C.K.toEuclideanLin Ψ=-(∑ j : N,copiedObservable j L Ψ) := by
      rw [actual_occupied_clock_K,countedGuideOperator,LinearMap.add_apply,LinearMap.sum_apply,
        LinearMap.smul_apply,LinearMap.id_apply]
      change (P:ℂ) • Ψ-((∑ j,copiedObservable j L Ψ)+(P:ℂ) • Ψ)=_
      abel
    rw [h,norm_neg]
    exact original_product_centered_lever_variance Ω hΩ L hL
  have hG j : copiedObservable j S.excessEnergy Ψ=0 := by
    rw [original_copied_operator_on_actual_product,hE]
    ext w
    change (∏ i,Function.update (fun _ : N=>Ω) j 0 i (w i))=0
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Function.update_self]
    rfl
  refine ⟨hΨ,?_⟩
  rw [original_occupied_guide_excess_split S E₀ k I ν Er P hI hν Ψ hΨ]
  have hwork : (∑ j : N,measuredExpectation (copiedObservable j S.excessEnergy) Ψ)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [measuredExpectation,hG,inner_zero_right,Complex.zero_re]
  rw [hwork,zero_add,←hKg]
  exact original_actual_rail_upper_from_mismatch C P Ψ

theorem original_actual_occupied_variational_upper {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (hΔ : 0<Δ) (hσ : 0≤σ) (hK : 0≤cK)
    (Ω : EuclideanSpace ℂ ι) (hΩ : ‖Ω‖=1)
    (hE : S.excessEnergy Ω=0) (hL : ⟪Ω,S.meanSubtractedLever Ω⟫_ℂ=0)
    (E₀ k I ν Er : ℝ) (hI : 0<I) (hν : 0<ν) :
    let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
    let P := (Fintype.card N : ℝ)*k
    let S₀ := {ε : ℝ | ∃ ψ : CopyWave N ι, ‖ψ‖=1 ∧ originalFibreExcess C E₀ P ψ=ε}
    0≤sInf S₀ ∧ sInf S₀≤(Fintype.card N : ℝ)*‖S.meanSubtractedLever Ω‖^2/(2*I) := by
  dsimp only
  let P := (Fintype.card N : ℝ)*k
  let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
  let ε := originalFibreExcess C E₀ P
  let S₀ := {u : ℝ | ∃ ψ : CopyWave N ι, ‖ψ‖=1 ∧ ε ψ=u}
  let Ψ : CopyWave N ι := genuineProductWave (fun _ : N=>Ω)
  have h := original_actual_product_trial_upper (N:=N) S Ω hΩ hE hL E₀ k I ν Er hI hν
  have hΨ : ε Ψ ∈ S₀ := ⟨Ψ,h.1,rfl⟩
  have h0 : ∀ u∈S₀,0≤u := by
    rintro _ ⟨ψ,hψ,rfl⟩
    exact (original_actual_fixed_fibre_charge_selection S hΔ hσ hK E₀ k I ν Er P hI hν ψ hψ).1
  exact ⟨le_csInf ⟨ε Ψ,hΨ⟩ h0,(csInf_le ⟨0,h0⟩ hΨ).trans h.2⟩

/-- The measured H-eigenray and K, not an assumed common ground of
H and K, give the exact original variational scale. -/
theorem original_actual_ground_ray_trial
    (H K : EuclideanSpace ℂ ι→ₗ[ℂ]EuclideanSpace ℂ ι)
    (hH : H.IsSymmetric) (hK : K.IsSymmetric)
    (Ω : EuclideanSpace ℂ ι) (hΩ : ‖Ω‖=1) (E₀ Δ : ℝ) (hΔ : 0<Δ)
    (hEigen : H Ω=(E₀:ℂ) • Ω)
    (hGap : ∀ q : EuclideanSpace ℂ ι, ⟪Ω,q⟫_ℂ=0 →
      Δ*‖q‖^2≤measuredExpectation (centeredObservable H E₀) q)
    (I ν Er : ℝ) (hI : 0<I) (hν : 0<ν) :
    let k := measuredExpectation K Ω
    let L := centeredObservable K k
    let S := guideGroundSlotFromRay H K hH hK Ω hΩ E₀ Δ hΔ hEigen hGap
    let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
    let P := (Fintype.card N : ℝ)*k
    let Ψ : CopyWave N ι := genuineProductWave (fun _ : N=>Ω)
    ‖Ψ‖=1 ∧ originalFibreExcess C E₀ P Ψ ≤ (Fintype.card N : ℝ)*‖L Ω‖^2/(2*I) := by
  dsimp only
  exact original_actual_product_trial_upper (N:=N)
    (guideGroundSlotFromRay H K hH hK Ω hΩ E₀ Δ hΔ hEigen hGap) Ω hΩ
    (by change H Ω-(E₀:ℂ) • Ω=0; rw [hEigen,sub_self])
    (original_centered_ground_lever_orthogonal K hK Ω hΩ) E₀ _ I ν Er hI hν

#print axioms original_actual_product_trial_upper
#print axioms original_actual_occupied_variational_upper
#print axioms original_actual_ground_ray_trial
end SAQG.Quantum.Section07
