import Quantum.Section07MacroscopicScale
import Quantum.Section07SharingGraph

/-! Exact normal-frame readout of the same occupied rail at its
actual inter-sector minimum. The constitutive calibration density
is used to define its k, not inserted as an output charge equality. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open scoped BigOperators InnerProductSpace
namespace SAQG.Quantum.Section07
open MatrixClock

theorem original_specific_charge_error_to_normal_readout
    (A J M s C P : ℝ) (hA : 0<A) (hs : 0<s) (hM : s^3=M)
    (hErr : |P/M-A*J/(2*Real.pi)|≤C/s) :
    |P/(2*A)-M*J/(4*Real.pi)|≤(C/(2*A))*s^2 := by
  have hM0 : 0<M := hM ▸ pow_pos hs _
  have hDiff : P/(2*A)-M*J/(4*Real.pi) =
      (M/(2*A))*(P/M-A*J/(2*Real.pi)) := by
    field_simp [hA.ne',hM0.ne',Real.pi_ne_zero]
    ring
  rw [hDiff,abs_mul,abs_of_pos (by positivity : 0<M/(2*A))]
  calc
    _ ≤ (M/(2*A))*(C/s) := mul_le_mul_of_nonneg_left hErr (by positivity)
    _ = _ := by rw [←hM]; field_simp [hA.ne',hs.ne']

variable {N ι : Type*} [Fintype N] [Fintype ι] [DecidableEq N] [DecidableEq ι]

theorem original_actual_minimum_normal_readout {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (hΔ : 0<Δ) (hσ : 0≤σ) (hK : 0≤cK)
    (Ω : EuclideanSpace ℂ ι) (hΩ : ‖Ω‖=1) (hE : S.excessEnergy Ω=0)
    (hL : ⟪Ω,S.meanSubtractedLever Ω⟫_ℂ=0)
    (E₀ A J I₁ ν Er : ℝ) (hA : 0<A) (hI₁ : 0<I₁) (hν : 0<ν)
    (hN : 1≤(Fintype.card N:ℝ)) :
    let M : ℝ := Fintype.card N
    let s := M^(1/3:ℝ)
    let k := A*J/(2*Real.pi)
    ∃ P : ℝ, ∃ ψ : CopyWave N ι, ∃ hI : 0<I₁*s^2,
      let C := actualOccupiedGuideClock (N:=N) S E₀ k (I₁*s^2) ν Er hI hν
      let ε := originalFibreExcess C E₀ P ψ
      let B := ‖S.meanSubtractedLever Ω‖^2/(2*I₁)
      ‖ψ‖=1 ∧ (∀ P' (ψ' : CopyWave N ι), ‖ψ'‖=1→ε≤originalFibreExcess C E₀ P' ψ') ∧
      0≤ε ∧ ε≤B*s ∧
      |P/(2*A)-M*J/(4*Real.pi)|≤(sourceChargeConstant σ Δ I₁ ν cK B/(2*A))*s^2 := by
  dsimp only
  let M : ℝ := Fintype.card N
  let s := M^(1/3:ℝ)
  let k := A*J/(2*Real.pi)
  obtain ⟨P,ψ,hI,hψ,hmin,hE₀,hEB,hP,_⟩ :=
    original_minimizing_actual_copy_scale (N:=N) S hΔ hσ hK Ω hΩ hE hL E₀ k I₁ ν Er hI₁ hν hN
  obtain ⟨hs,hsM⟩ := original_copy_cube_root M hN
  have hs₀ : 0<s := zero_lt_one.trans_le hs
  exact ⟨P,ψ,hI,hψ,hmin,hE₀,hEB,
    original_specific_charge_error_to_normal_readout A J M s _ P hA hs₀ hsM hP⟩

theorem original_calibrated_prepared_charge_exact (A J M : ℝ) (hA : 0<A) :
    (M*(A*J/(2*Real.pi)))/(2*A)=M*J/(4*Real.pi) := by
  field_simp [hA.ne',Real.pi_ne_zero]
  norm_num

#print axioms original_specific_charge_error_to_normal_readout
#print axioms original_actual_minimum_normal_readout
#print axioms original_calibrated_prepared_charge_exact
end SAQG.Quantum.Section07
