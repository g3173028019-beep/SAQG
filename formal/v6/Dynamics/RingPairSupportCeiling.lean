import Dynamics.RingPairBaseLaw
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-! The original finite port and bounded rectangular exposure supply a
uniform ceiling on every squared mass without choosing smooth eigenlabels. -/
noncomputable section
open Matrix MeasureTheory Set ProbabilityTheory SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ringPairCeiling (S : SpectralPort ι) (B : ℝ) : ℝ :=
  ‖(Matrix.diagonal (fun i => S.mass i^2) : Matrix ι ι ℝ)‖ +
    |B| * ‖Matrix.vecMulVec (spectralColumn S) (spectralColumn S)‖

theorem loaded_level_ceiling (S : SpectralPort ι) (B : ℝ) (c : LoadRange B) (i : ι) :
    (loadedPort S c.val c.property.1).mass i ≤ ringPairCeiling S B := by
  let H := (loaded_posDef S c.val c.property.1).isHermitian
  have ht := spectrum.norm_le_norm_of_mem (H.eigenvalues_mem_spectrum_real i)
  have hx : (loadedPort S c.val c.property.1).mass i = H.eigenvalues i := rfl
  rw [← hx,Real.norm_eq_abs] at ht
  refine ((le_abs_self _).trans ht).trans ?_
  unfold ringPairCeiling loadedSquaredMass
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg c.property.1]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (c.property.2.trans (le_abs_self B)) (norm_nonneg (Matrix.vecMulVec (spectralColumn S) (spectralColumn S))))

theorem loaded_level_law_ceiling (S : SpectralPort ι) (B : ℝ) (c : LoadRange B) :
    ∀ᵐ v ∂loadedLevelLaw S B c, v ≤ ringPairCeiling S B := by
  unfold loadedLevelLaw
  rw [ae_finsetSum_measure_iff]
  intro i _
  have H : ∀ᵐ v ∂Measure.dirac ((loadedPort S c.val c.property.1).mass i), v ≤ ringPairCeiling S B :=
    (ae_dirac_iff (measurableSet_Iic : MeasurableSet (Iic (ringPairCeiling S B)))).2
      (loaded_level_ceiling S B c i)
  exact ((Measure.AbsolutelyContinuous.rfl : Measure.dirac _ ≪ Measure.dirac _).smul_left _).ae_le H

theorem ring_pair_base_ceiling (S : SpectralPort ι) (x a b : ℝ) :
    let K := ringPairCeiling S (max 0 (x+a+b))
    ∀ᵐ ab ∂ringPairBaseMeasure S x a b, ab.1 ≤ K ∧ ab.2 ≤ K := by
  let B := max 0 (x+a+b)
  let K := ringPairCeiling S B
  change ∀ᵐ ab ∂(ringPairBaseKernel S x a b ∘ₘ exposureMeasure a b), ab ∈ (Iic K ×ˢ Iic K)
  apply Measure.ae_comp_of_ae_ae (p:=fun ab : ℝ×ℝ => ab ∈ (Iic K ×ˢ Iic K))
    ((measurableSet_Iic : MeasurableSet (Iic K)).prod measurableSet_Iic)
  filter_upwards with q
  unfold ringPairBaseKernel
  rw [Kernel.comap_apply,Kernel.prod_apply]
  have h := loaded_level_law_ceiling S B (clippedLoad x B (le_max_left _ _) q)
  exact (Measure.ae_prod_iff_ae_ae ((measurableSet_Iic : MeasurableSet (Iic K)).prod measurableSet_Iic)).2
    (h.mono fun i hi => h.mono fun j hj => ⟨hi,hj⟩)

theorem ring_physical_pair_support_box (S : SpectralPort ι) (x a b δ : ℝ)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    let C := ringPairCeiling S (max 0 (x+a+b)) - δ
    ∀ᵐ q ∂ringPhysicalPairMeasure S x a b,
      q.2 ∈ Icc (0:ℝ) 1 ∧ δ ≤ q.1.1 ∧ δ ≤ q.1.2 ∧ |q.1.2-q.1.1| ≤ C := by
  let K := ringPairCeiling S (max 0 (x+a+b))
  rw [ring_pair_fraction_product]
  have := parameter_probability
  have hm : Measurable (fun q : ResolvedPair => |q.1.2-q.1.1|) := by fun_prop
  have hC : MeasurableSet {q : ResolvedPair | q.2 ∈ Icc (0:ℝ) 1 ∧ δ ≤ q.1.1 ∧
      δ ≤ q.1.2 ∧ |q.1.2-q.1.1| ≤ K-δ} :=
    (measurable_snd measurableSet_Icc).inter
      ((measurableSet_le measurable_const (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_le measurable_const (measurable_snd.comp measurable_fst)).inter
          (measurableSet_le hm measurable_const)))
  apply (Measure.ae_prod_iff_ae_ae hC).2
  filter_upwards [ring_pair_base_gap S x a b δ hg, ring_pair_base_ceiling S x a b] with q hg hq
  filter_upwards [parameter_ae] with u hu
  exact ⟨Ioo_subset_Icc_self hu, hg.1, hg.2,
    abs_le.2 ⟨by linarith [hg.2,hq.1],by linarith [hg.1,hq.2]⟩⟩

#print axioms loaded_level_ceiling
#print axioms loaded_level_law_ceiling
#print axioms ring_pair_base_ceiling
#print axioms ring_physical_pair_support_box
end SAQG.Full.Dynamics
