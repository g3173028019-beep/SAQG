import Dynamics.Section16PoleMeasure
import Dynamics.Section16PoleDensity

/-! Actual measure-level mixture of the collective equal-root
frequency Jacobians. No density of the original load law, and no
measurable selection of eigenvectors, is needed for the Tonelli step. -/
namespace SAQG.Full.Dynamics.Section16PoleDensityMeasure
open MeasureTheory Set Filter SAQG.Quantum
open Section16PoleMeasure Section16PoleDensity
open scoped ENNReal
noncomputable section
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability
set_option maxHeartbeats 1250000

def singleDensity (y s : ℝ) : ℝ≥0∞ :=
  if 4*y<s then 2*oneBranchPairDensity (Real.sqrt y) (Real.sqrt y) 1 s else 0

def mixedDensity (ν : Measure ℝ) (s : ℝ) : ℝ≥0∞ := ∫⁻ y, singleDensity y s ∂ν

theorem singleDensity_joint_measurable :
    Measurable (fun ys : ℝ×ℝ=>singleDensity ys.1 ys.2) := by
  unfold singleDensity oneBranchPairDensity pairDiscriminant
  exact Measurable.ite (measurableSet_lt
    (measurable_const.mul measurable_fst) measurable_snd) (by fun_prop) measurable_const

private theorem single_law_probe (y : ℝ) (hy : 0<y) (b : ℝ→ℝ≥0∞) (hb : Measurable b) :
    (∫⁻ s, b s ∂collectiveSingleLaw y)=∫⁻ s, singleDensity y s*b s := by
  have H : Measurable (fun s=>2*oneBranchPairDensity (Real.sqrt y) (Real.sqrt y) 1 s) :=
    measurable_const.mul (one_branch_pair_density_measurable _ _ _)
  rw [collective_single_law_density y hy,lintegral_withDensity_eq_lintegral_mul _ H hb,
    ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro s
  by_cases hs : 4*y<s
  · simp [singleDensity,hs,mem_Ioi]
  · simp [singleDensity,hs,mem_Ioi]

private theorem pole_measure_single_law_probe (ν : Measure ℝ) [IsFiniteMeasure ν] (δ : ℝ)
    (hg : ∀ᵐ y ∂ν, δ≤y) (b : ℝ→ℝ≥0∞) (hb : Measurable b) :
    (∫⁻ s, b s ∂poleMeasure ν δ)=∫⁻ y, ∫⁻ s, b s ∂collectiveSingleLaw y ∂ν := by
  let F := fun q : ℝ×ℝ=>b (poleFrequency q)
  have HF : Measurable F := hb.comp poleFrequency_measurable
  have H : Measurable (fun y=>∫⁻ u, F (y,u) ∂parameterMeasure) := HF.lintegral_prod_right'
  rw [poleMeasure,lintegral_map hb poleFrequency_measurable,lintegral_prod F HF.aemeasurable,
    weightedGap,lintegral_withDensity_eq_lintegral_mul _ (inverseDensity_measurable _) H]
  apply lintegral_congr_ae
  filter_upwards [hg] with y hy
  change inverseDensity δ y*(∫⁻ u, b (y/parameterFraction u) ∂parameterMeasure)=_
  have hP : Measurable (fun u : ℝ=>y/parameterFraction u) := by unfold parameterFraction; fun_prop
  have hPB : Measurable (fun u : ℝ=>b (y/parameterFraction u)) := hb.comp hP
  rw [collectiveSingleLaw,lintegral_map hb hP,
    lintegral_withDensity_eq_lintegral_mul _ measurable_const hPB]
  rw [inverseDensity,max_eq_right hy]
  change ENNReal.ofReal (y⁻¹)*(∫⁻ u, b (y/parameterFraction u) ∂parameterMeasure) =
    ∫⁻ u, ENNReal.ofReal (y⁻¹)*b (y/parameterFraction u) ∂parameterMeasure
  exact (lintegral_const_mul _ hPB).symm

theorem pole_measure_is_mixed_density (ν : Measure ℝ) [IsFiniteMeasure ν] (δ : ℝ)
    (hd : 0<δ) (hg : ∀ᵐ y ∂ν, δ≤y) :
    poleMeasure ν δ=volume.withDensity (mixedDensity ν) := by
  have hM : Measurable (mixedDensity ν) := singleDensity_joint_measurable.lintegral_prod_left'
  apply (Measure.ext_iff_lintegral _).2
  intro b hb
  have HB : Measurable (fun p : ℝ×ℝ=>singleDensity p.1 p.2*b p.2) :=
    singleDensity_joint_measurable.mul (hb.comp measurable_snd)
  rw [pole_measure_single_law_probe ν δ hg b hb,lintegral_withDensity_eq_lintegral_mul _ hM hb]
  calc
    _ = ∫⁻ y, ∫⁻ s, singleDensity y s*b s ∂volume ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hg] with y hy
      exact single_law_probe y (hd.trans_le hy) b hb
    _ = ∫⁻ s, ∫⁻ y, singleDensity y s*b s ∂ν ∂volume :=
      lintegral_lintegral_swap HB.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro s
      have hSM : Measurable (fun y : ℝ=>singleDensity y s) :=
        singleDensity_joint_measurable.comp measurable_prodMk_right
      exact lintegral_mul_const (b s) hSM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_pole_measure_is_mixed_density (S : SpectralPort ι) (x a b δ : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    (actualPoleMeasure S x a b δ hd hg).mu=volume.withDensity (mixedDensity (axialGapMeasure S x a b)) :=
  pole_measure_is_mixed_density _ δ hd (axialGapMeasure_gap S x a b δ hg)

#print axioms pole_measure_is_mixed_density
#print axioms actual_pole_measure_is_mixed_density
end
end SAQG.Full.Dynamics.Section16PoleDensityMeasure
