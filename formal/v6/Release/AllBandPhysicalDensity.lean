import Release.MeasuredAllTimelike
import Dynamics.LoadedBranchChart
import Release.AllBandExposure

/-! The all-energy positive clamped representative expressed through
the exact smooth physical branches and genuine summed exposure law. -/
namespace SAQG.Release.AllBandPhysicalDensity
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LoadedBranches SAQG.Full.Dynamics.LoadedBranchChart
open SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Release.MeasuredAllTimelike SAQG.Release.MeasuredTimelike
open SAQG.Release.AllBandExposure MeasureTheory Set ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def sampler (S : SpectralPort ι) (x a b : ℝ) : Kernel (ℝ×ℝ) ResolvedPair :=
  (pairSamplingKernel S (max 0 (x+a+b))).comap
    (clippedLoad x (max 0 (x+a+b)) (le_max_left _ _))
    (clippedLoad_measurable x (max 0 (x+a+b)) (le_max_left _ _))

private instance sampler_markov (S : SpectralPort ι) (x a b : ℝ) :
    IsMarkovKernel (sampler S x a b) := by unfold sampler; infer_instance

private theorem exact_sample_eval (S : SpectralPort ι) (x a b : ℝ) (q : ℝ×ℝ)
    (hu : q.1 ∈ Ioc 0 a) (hv : q.2 ∈ Ioc 0 b) (s : ℝ)
    (hc : 0 ≤ x+q.1+q.2) :
    (∫⁻ ξ, physicalPairDensity s ξ ∂sampler S x a b q) =
      ∑ ij : ι×ι, ENNReal.ofReal (loadedPairWeight S (x+q.1+q.2) hc ij.1 ij.2) *
        physicalPairDensity s (((loadedPort S (x+q.1+q.2) hc).mass ij.1,
          (loadedPort S (x+q.1+q.2) hc).mass ij.2),0) := by
  let B := max 0 (x+a+b)
  let c := x+q.1+q.2
  have hl : c ≤ B :=
    (show c ≤ x+a+b by unfold c; linarith [hu.2,hv.2]).trans (le_max_right _ _)
  have hq : clippedLoad x B (le_max_left _ _) q = (⟨c,hc,hl⟩ : LoadRange B) := by
    apply Subtype.ext
    exact (congrArg (max 0) (min_eq_right hl)).trans (max_eq_right hc)
  unfold sampler
  rw [Kernel.comap_apply]
  change (∫⁻ ξ, physicalPairDensity s ξ ∂pairSamplingKernel S B
    (clippedLoad x B (le_max_left _ _) q)) = _
  have hMeas : Measurable (physicalPairDensity s) :=
    physicalPairDensity_measurable.comp (measurable_const.prodMk measurable_id)
  rw [hq,lintegral_samplingKernel S B _ (physicalPairDensity s) hMeas]
  apply Finset.sum_congr rfl
  intro ij _
  congr 1
  have heq (t : ℝ) : physicalPairDensity s (((loadedPort S c hc).mass ij.1,
      (loadedPort S c hc).mass ij.2),t) =
      physicalPairDensity s (((loadedPort S c hc).mass ij.1,
        (loadedPort S c hc).mass ij.2),0) := rfl
  simp_rw [heq,lintegral_const,parameter_probability.measure_univ,mul_one]
  rfl

variable (S : SpectralPort ι) (hv : ∀ i, 0 < S.w i)
  (hd : Function.Injective (baseGap S))

theorem branch_continuousOn (i : ι) : ContinuousOn (branch S hv hd i) (Ici 0) :=
  fun c hc => (branch_contDiffWithinAt S hv hd i c hc).continuousWithinAt

theorem branch_measurable (i : ι) : Measurable (branch S hv hd i) := by
  classical
  have h := (branch_continuousOn S hv hd i).measurable_piecewise
    (g := fun _ => baseGap S i) continuousOn_const measurableSet_Ici
  have he : (Ici (0:ℝ)).piecewise (branch S hv hd i) (fun _ => baseGap S i) = branch S hv hd i := by
    ext c
    by_cases hc : 0 ≤ c <;> simp [branch,piecewise,hc]
  exact he ▸ h

theorem projector_measurable (i : ι) : Measurable (projector S hv hd i) := by
  classical
  let g := fun c : ℝ => (chartSlope S i (branch S hv hd i c))⁻¹
  have hS : Measurable (chartSlope S i) := by unfold chartSlope chartDen regularSlope regularSum; fun_prop
  have hG : Measurable g := (hS.comp (branch_measurable S hv hd i)).inv
  have he : (Ici (0:ℝ)).piecewise g (fun _ => S.w i) = projector S hv hd i := by
    ext c
    by_cases hc : 0 ≤ c
    · simp only [piecewise,mem_Ici,ite_eq_left hc]
      exact branch_inverse_slope S hv hd i c hc
    · simp only [piecewise,mem_Ici,ite_eq_right hc]
      simp [projector,hc]
  rw [← he]
  exact hG.piecewise measurableSet_Ici measurable_const

/-- One of the genuine ordered pair contributions in squared-mass coordinates. -/
def physicalBranchDensity (ij : ι×ι) (c s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (projector S hv hd ij.1 c * projector S hv hd ij.2 c) *
    physicalPairDensity s ((branch S hv hd ij.1 c,branch S hv hd ij.2 c),0)

theorem physicalBranchDensity_measurable (ij : ι×ι) (s : ℝ) :
    Measurable (fun c => physicalBranchDensity S hv hd ij c s) := by
  unfold physicalBranchDensity
  apply (ENNReal.measurable_ofReal.comp
    ((projector_measurable S hv hd ij.1).mul (projector_measurable S hv hd ij.2))).mul
  exact physicalPairDensity_measurable.comp
    (measurable_const.prodMk (((branch_measurable S hv hd ij.1).prodMk
      (branch_measurable S hv hd ij.2)).prodMk measurable_const))

/-- Physical all-energy clamped density is exactly a finite sum of
literal one-dimensional exposure integrals, with each ordered branch
pair using its own moving upper Källén threshold. -/
theorem actual_density_all_branches (x a b s : ℝ) (hx : 0 ≤ x) :
    actualClampedDensityENNReal S x a b s =
      ∑ ij : ι×ι, ∫⁻ t, ENNReal.ofReal (exposureProfile a b t) *
        physicalBranchDensity S hv hd ij (x+t) s := by
  have hMeas : Measurable (physicalPairDensity s) :=
    physicalPairDensity_measurable.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ ξ, physicalPairDensity s ξ ∂(exposureMeasure a b).bind (sampler S x a b)) = _
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hMeas.aemeasurable]
  calc
    _ = ∫⁻ q, ∑ ij : ι×ι, physicalBranchDensity S hv hd ij (x+(q.1+q.2)) s
          ∂exposureMeasure a b := by
      apply lintegral_congr_ae
      filter_upwards [exposure_support_inner a b] with q hq
      have hc : 0 ≤ x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
      rw [exact_sample_eval S x a b q hq.1 hq.2 s hc,← add_assoc]
      let p := physicalLabels S hv hd (x+q.1+q.2)
      let e := p.prodCongr p
      have hR (ij : ι×ι) : physicalBranchDensity S hv hd ij (x+q.1+q.2) s =
          ENNReal.ofReal (loadedPairWeight S (x+q.1+q.2) hc
            (e ij).1 (e ij).2) *
          physicalPairDensity s (((loadedPort S (x+q.1+q.2) hc).mass (e ij).1,
            (loadedPort S (x+q.1+q.2) hc).mass (e ij).2),0) := by
        simp only [physicalBranchDensity,branch_eq S hv hd _ hc,projector_eq S hv hd _ hc]
        rfl
      simp_rw [hR]
      exact (e.sum_comp _).symm
    _ = ∑ ij : ι×ι, ∫⁻ q, physicalBranchDensity S hv hd ij (x+(q.1+q.2)) s
          ∂exposureMeasure a b := by
      rw [lintegral_finsetSum']
      exact fun ij _ => ((physicalBranchDensity_measurable S hv hd ij s).comp
        (measurable_const.add (measurable_fst.add measurable_snd))).aemeasurable
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ij _
      exact exposure_sum_density a b _ ((physicalBranchDensity_measurable S hv hd ij s).comp
        (measurable_const.add measurable_id))

#print axioms actual_density_all_branches

end
end SAQG.Release.AllBandPhysicalDensity
