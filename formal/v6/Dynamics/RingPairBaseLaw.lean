import Dynamics.RingMeasuredPairTransport

/-! Recover the exact independent Feynman fraction over the measured
ordered-pair base law, including support of both original visible masses. -/
noncomputable section
open MeasureTheory Set ProbabilityTheory SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ringPairBaseKernel (S : SpectralPort ι) (x a b : ℝ) : Kernel (ℝ×ℝ) (ℝ×ℝ) :=
  ((loadedLevelKernel S (max 0 (x+a+b))).prod (loadedLevelKernel S (max 0 (x+a+b)))).comap
    (clippedLoad x (max 0 (x+a+b)) (le_max_left _ _))
    (clippedLoad_measurable x (max 0 (x+a+b)) (le_max_left _ _))

instance ringPairBaseKernel_markov (S : SpectralPort ι) (x a b : ℝ) :
    IsMarkovKernel (ringPairBaseKernel S x a b) := by unfold ringPairBaseKernel; infer_instance

def ringPairBaseMeasure (S : SpectralPort ι) (x a b : ℝ) : Measure (ℝ×ℝ) :=
  ringPairBaseKernel S x a b ∘ₘ exposureMeasure a b

instance ringPairBaseMeasure_finite (S : SpectralPort ι) (x a b : ℝ) :
    IsFiniteMeasure (ringPairBaseMeasure S x a b) := by
  have : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  unfold ringPairBaseMeasure
  infer_instance

theorem ring_pair_fraction_product (S : SpectralPort ι) (x a b : ℝ) :
    ringPhysicalPairMeasure S x a b = (ringPairBaseMeasure S x a b).prod parameterMeasure := by
  have := parameter_probability
  have hK (q : ℝ×ℝ) : ringPhysicalPairKernel S x a b q =
      (ringPairBaseKernel S x a b q).prod parameterMeasure := by
    unfold ringPhysicalPairKernel ringPairBaseKernel pairSamplingKernel
    rw [Kernel.comap_apply,Kernel.comap_apply,Kernel.prod_apply,Kernel.const_apply]
  symm
  apply Measure.prod_eq
  intro A B hA hB
  unfold ringPhysicalPairMeasure ringPairBaseMeasure
  rw [Measure.bind_apply (hA.prod hB) (Kernel.aemeasurable _),
      Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp_rw [hK,Measure.prod_prod]
  exact lintegral_mul_const _ ((ringPairBaseKernel S x a b).measurable_coe hA)

theorem ring_pair_base_gap (S : SpectralPort ι) (x a b δ : ℝ)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    ∀ᵐ ab ∂ringPairBaseMeasure S x a b, δ ≤ ab.1 ∧ δ ≤ ab.2 := by
  change ∀ᵐ ab ∂(ringPairBaseKernel S x a b ∘ₘ exposureMeasure a b),
    ab ∈ (Ici δ ×ˢ Ici δ)
  apply Measure.ae_comp_of_ae_ae (p:=fun ab : ℝ×ℝ => ab ∈ (Ici δ ×ˢ Ici δ))
    ((measurableSet_Ici : MeasurableSet (Ici δ)).prod measurableSet_Ici)
  filter_upwards with q
  unfold ringPairBaseKernel
  rw [Kernel.comap_apply,Kernel.prod_apply]
  let L := max 0 (x+a+b)
  let c := clippedLoad x L (le_max_left _ _) q
  have h := loadedLevelLaw_gap S L δ c hg
  exact (Measure.ae_prod_iff_ae_ae ((measurableSet_Ici : MeasurableSet (Ici δ)).prod measurableSet_Ici)).2
    (h.mono fun i hi => h.mono fun j hj => ⟨hi,hj⟩)

#print axioms ring_pair_fraction_product
#print axioms ring_pair_base_gap
end SAQG.Full.Dynamics
