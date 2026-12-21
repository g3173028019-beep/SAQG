import Dynamics.MovingShearUVAnchor
import Release.MeasuredAllTimelike

/-! Original ordered pair sampler on the true independent-load
rectangle. No choice of a continuous eigenframe is needed. -/
namespace SAQG.Full.Dynamics.MovingShearUVActualPair
open SAQG.Quantum MeasureTheory Set ProbabilityTheory
open SAQG.Full.Dynamics.LoadedSecular SAQG.Release.MeasuredTimelike MovingShearUVAnchor
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 650000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def actualBoundedLoad (x a b : ℝ) (q : ℝ×ℝ) : LoadRange (max 0 (x+a+b)) :=
  clippedLoad x (max 0 (x+a+b)) (le_max_left _ _) q

theorem original_pair_sampler_actual_probe (S : SpectralPort ι) (x a b : ℝ)
    (g : ResolvedPair → ℝ≥0∞) (hG : Measurable g) :
    (∫⁻ ξ, g ξ ∂actualSamples S x a b) =
      ∫⁻ q, ∑ ij : ι×ι,
        ENNReal.ofReal (loadedPairWeight S (actualBoundedLoad x a b q).val
          (actualBoundedLoad x a b q).property.1 ij.1 ij.2) *
        ∫⁻ u, g (((loadedPort S (actualBoundedLoad x a b q).val
          (actualBoundedLoad x a b q).property.1).mass ij.1,
          (loadedPort S (actualBoundedLoad x a b q).val
          (actualBoundedLoad x a b q).property.1).mass ij.2),u) ∂parameterMeasure
      ∂exposureMeasure a b := by
  let B := max 0 (x+a+b)
  have ML : Measurable (actualBoundedLoad x a b) :=
    clippedLoad_measurable x B (le_max_left _ _)
  let k := (pairSamplingKernel S B).comap (actualBoundedLoad x a b) ML
  change (∫⁻ ξ, g ξ ∂(exposureMeasure a b).bind k)=_
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hG.aemeasurable]
  apply lintegral_congr
  intro q
  rw [show k q=pairSamplingKernel S B (actualBoundedLoad x a b q) by unfold k; rw [Kernel.comap_apply]]
  exact lintegral_samplingKernel S B _ g hG

theorem original_pair_sampler_actual_load_on_rectangle (x a b : ℝ) (q : ℝ×ℝ)
    (hx : 0≤x) (qu : q.1∈Ioc 0 a) (qv : q.2∈Ioc 0 b) :
    (actualBoundedLoad x a b q).val=x+q.1+q.2 := by
  have h0 : 0≤x+q.1+q.2 := by linarith [qu.1,qv.1]
  have h1 : x+q.1+q.2≤max 0 (x+a+b) :=
    (show x+q.1+q.2≤x+a+b by linarith [qu.2,qv.2]).trans (le_max_right _ _)
  unfold actualBoundedLoad clippedLoad
  change max 0 (min (max 0 (x+a+b)) (x+q.1+q.2))=_
  rw [min_eq_right h1,max_eq_right h0]

theorem original_pair_sampler_mass_square_box (S : SpectralPort ι) (x a b δ : ℝ)
    (hg : ∀ i, δ≤S.mass i^2) :
    ∀ᵐ q ∂actualSamples S x a b,
      q.1.1∈Icc δ (SAQG.Release.MixedKernelLog.ceilingMass S (max 0 (x+a+b))) ∧
      q.1.2∈Icc δ (SAQG.Release.MixedKernelLog.ceilingMass S (max 0 (x+a+b))) := by
  let B := max 0 (x+a+b)
  let T := SAQG.Release.MixedKernelLog.ceilingMass S B
  let C : Set ResolvedPair := {q | q.1.1∈Icc δ T ∧ q.1.2∈Icc δ T}
  have M : MeasurableSet C :=
    (measurableSet_Icc.preimage (measurable_fst.comp measurable_fst)).inter
      (measurableSet_Icc.preimage (measurable_snd.comp measurable_fst))
  change ∀ᵐ q ∂actualSamples S x a b, q∈C
  rw [ae_iff]
  change actualSamples S x a b Cᶜ=0
  rw [← lintegral_indicator_one M.compl]
  let K := Cᶜ.indicator (fun _ : ResolvedPair => (1:ℝ≥0∞))
  change (∫⁻ q, K q ∂actualSamples S x a b)=0
  rw [original_pair_sampler_actual_probe S x a b K (measurable_const.indicator M.compl)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards with q
  let l := actualBoundedLoad x a b q
  let P := loadedPort S l.val l.property.1
  have Pu (i : ι) : P.mass i∈Icc δ T := ⟨
    loaded_gap S l.val δ l.property.1 hg i,
    SAQG.Release.MixedKernelLog.loaded_eigenvalue_ceiling S l.property.1 l.property.2 i⟩
  have E (i j : ι) (u : ℝ) : K ((P.mass i,P.mass j),u)=0 :=
    indicator_of_notMem (show ((P.mass i,P.mass j),u)∉Cᶜ from fun h=>h ⟨Pu i,Pu j⟩) (fun _=>(1:ℝ≥0∞))
  change (∑ ij : ι×ι, ENNReal.ofReal (loadedPairWeight S l.val l.property.1 ij.1 ij.2) *
    ∫⁻ u, K ((P.mass ij.1,P.mass ij.2),u) ∂parameterMeasure)=0
  simp_rw [E,lintegral_zero,mul_zero,Finset.sum_const_zero]

theorem original_pair_sampler_first_moment_at_load (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) :
    (∑ ij : ι×ι, loadedPairWeight S c hc ij.1 ij.2*
      ((loadedPort S c hc).mass ij.1+(loadedPort S c hc).mass ij.2)) =
      2*((∑ i, S.w i*S.mass i^2)+c) := by
  let P := loadedPort S c hc
  have H := original_first_loaded_mass_moment S c hc
  rw [Fintype.sum_prod_type]
  change (∑ i : ι, ∑ j : ι, P.p i*P.p j*(P.mass i+P.mass j))=_
  have A (i j : ι) : P.p i*P.p j*(P.mass i+P.mass j)=
      (P.p i*P.mass i)*P.p j+P.p i*(P.p j*P.mass j) := by ring
  simp_rw [A,Finset.sum_add_distrib,←Finset.mul_sum,P.p_unit,mul_one]
  rw [← Finset.sum_mul,P.p_unit,one_mul]
  rw [show (∑ i,P.p i*P.mass i)=(∑ i,S.w i*S.mass i^2)+c from H]
  ring

theorem original_pair_sampler_log_moment_at_load (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) :
    (∑ ij : ι×ι, loadedPairWeight S c hc ij.1 ij.2*
      Real.log (loadedPairMass S c hc ij.1*loadedPairMass S c hc ij.2)) =
      ∑ i, (loadedPort S c hc).p i*Real.log ((loadedPort S c hc).mass i) := by
  let P := loadedPort S c hc
  rw [Fintype.sum_prod_type]
  have E (i j : ι) :
      Real.log (loadedPairMass S c hc i*loadedPairMass S c hc j)=
      Real.log (P.mass i)/2+Real.log (P.mass j)/2 := by
    rw [Real.log_mul (loadedPairMass_pos S c hc i).ne' (loadedPairMass_pos S c hc j).ne']
    change Real.log (Real.sqrt (P.mass i))+Real.log (Real.sqrt (P.mass j))=_
    rw [Real.log_sqrt (P.positive i).le,Real.log_sqrt (P.positive j).le]
  simp_rw [E]
  change (∑ i : ι, ∑ j : ι, P.p i*P.p j*(Real.log (P.mass i)/2+Real.log (P.mass j)/2))=_
  have A (i j : ι) : P.p i*P.p j*(Real.log (P.mass i)/2+Real.log (P.mass j)/2)=
      (P.p i*(Real.log (P.mass i)/2))*P.p j+P.p i*(P.p j*(Real.log (P.mass j)/2)) := by ring
  simp_rw [A,Finset.sum_add_distrib,←Finset.mul_sum,P.p_unit,mul_one]
  rw [←Finset.sum_mul,P.p_unit,one_mul]
  have H (i : ι) : P.p i*(Real.log (P.mass i)/2)=(P.p i*Real.log (P.mass i))/2 := by ring
  simp_rw [H,← Finset.sum_div]
  ring

#print axioms original_pair_sampler_actual_probe
#print axioms original_pair_sampler_actual_load_on_rectangle
#print axioms original_pair_sampler_mass_square_box
#print axioms original_pair_sampler_first_moment_at_load
#print axioms original_pair_sampler_log_moment_at_load
end
end SAQG.Full.Dynamics.MovingShearUVActualPair
