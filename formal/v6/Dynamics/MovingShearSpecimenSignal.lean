import Dynamics.MovingShearReconstructionPreparation

/-! §30.3: for the same originally prepared specimen, the actual pair
signal and its difference from the transmitted pole both have
two-sided Δ^(3/2) bounds, not just the transmitted reference itself. -/
namespace SAQG.Full.Dynamics.MovingShearSpecimenSignal
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio SAQG.Full.Dynamics.Section16PoleOnset
open SAQG.Full.Dynamics.MovingShearSpecimen SAQG.Full.Dynamics.MovingShearSpecimenOptical
open SAQG.Full.Dynamics.MovingShearSpecimenScale SAQG.Full.Dynamics.MovingShearFirstOptical
open SAQG.Release.MeasuredFirstBranch SAQG.Release.FirstBandProfile MeasureTheory Set
noncomputable section
set_option maxHeartbeats 850000

theorem original_actual_specimen_pair_and_difference_absolute_scale (S : SpectralPort (Fin 2))
    (M m Δ : ℝ) (hM : 0<M) (hm : 0<m) (hΔ : 0<Δ) (hWidth : Δ<2*m^2)
    (hS : ∀ i, S.mass i=specimenMass m Δ i) (hw0 : S.w 0=1/2) (hw1 : S.w 1=1/2)
    (hd : Function.Injective (baseGap S)) :
    ∃ hg : ∀ i, m^2≤S.mass i^2,
      let Q := mixedExposureShearMeasure S 0 Δ Δ (m^2) le_rfl (by positivity) hg
      let B := actualSpecimenFirstTwo S m Δ hΔ hS
      let lo := edge S 0
      let hi := window S B 0 Δ Δ le_rfl
      let R := fun h => regularRatio S B.first (lowest S 0+h) (lowest S 0)
      let p := (Ioo lo hi).piecewise (density R lo) (spectralDensity Q)
      let s := 4*m^2+Δ
      let ρ := clampedPairAbsorption p M s
      let ρp := poleTraceDensity S M 0 Δ Δ le_rfl hΔ.le hΔ.le s
      let L := M*(2*m)/(96*Real.pi)*Δ^((3:ℝ)/2)
      let U := M*(Real.sqrt 6*m)/(96*Real.pi)*Δ^((3:ℝ)/2)
      p =ᵐ[volume] spectralDensity Q ∧
        (17/25)*L<ρ ∧ ρ<(4/5)*U ∧ (1/5)*L<ρp-ρ ∧ ρp-ρ<(8/25)*U := by
  obtain ⟨hg,hp,_,hLow,hHigh⟩ :=
    original_specimen_same_body_three_way_test S M m Δ hM hm hΔ hWidth hS hw0 hw1 hd
  refine ⟨hg,hp,?_⟩
  obtain ⟨hL,hU⟩ :=
    original_specimen_absolute_transmitted_signal S M m Δ hM hm hΔ hWidth hS hw0 hw1 hd
  let P := poleTraceDensity S M 0 Δ Δ le_rfl hΔ.le hΔ.le (4*m^2+Δ)
  have hP : 0<P := (show 0<M*(2*m)/(96*Real.pi)*Δ^((3:ℝ)/2) by positivity).trans_le hL
  have hA := (lt_div_iff₀ hP).1 hLow
  have hB := (div_lt_iff₀ hP).1 hHigh
  refine ⟨?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ)≤17/25)).trans_lt hA
  · exact hB.trans_le (mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ)≤4/5))
  · have hC := mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ)≤1/5)
    linarith only [hB,hC]
  · have hC := mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ)≤8/25)
    linarith only [hA,hC]

#print axioms original_actual_specimen_pair_and_difference_absolute_scale
end
end SAQG.Full.Dynamics.MovingShearSpecimenSignal
