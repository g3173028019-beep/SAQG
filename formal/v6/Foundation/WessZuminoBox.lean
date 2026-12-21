import Foundation.WessZuminoVariation
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Actual local Wess--Zumino variation on a compact extension box,
using Bochner integration and oriented rectangular Stokes. This
chooses an extension chart; no topological extension independence,
gauged boundary completion, or quantization is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

abbrev Space3 := Fin 3 → ℝ
abbrev VariationChart := ℝ × Space3

def spaceBasis (i : Fin 3) : Space3 := Pi.single i 1

def liftBasis (i : Fin 3) : VariationChart := (0,spaceBasis i)

def variationBasis : VariationChart := (1,0)

noncomputable def chartCube (U : SmoothSU3 VariationChart) : VariationChart → ℂ :=
  cubeDensity U (liftBasis 0) (liftBasis 1) (liftBasis 2)

noncomputable def chartVariation (U : SmoothSU3 VariationChart) (p : VariationChart) : ℂ :=
  dC (chartCube U) p variationBasis

noncomputable def faceCurrent (U : SmoothSU3 VariationChart) (r : ℝ)
    (i : Fin 3) (x : Space3) : ℂ :=
  cartanDensity U variationBasis (liftBasis (i+1)) (liftBasis (i+2)) (r,x)

noncomputable def boundaryFlux (U : SmoothSU3 VariationChart) (r : ℝ) (a b : Space3) : ℂ :=
  ∑ i : Fin 3, ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      faceCurrent U r i (Fin.insertNth i (b i) x)) -
    ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      faceCurrent U r i (Fin.insertNth i (a i) x))

theorem chartCube_contDiff (U : SmoothSU3 VariationChart) : ContDiff ℝ 1 (chartCube U) :=
  cubeDensity_contDiff_one U _ _ _

theorem chartVariation_continuous (U : SmoothSU3 VariationChart) : Continuous (chartVariation U) :=
  (ContinuousLinearMap.apply ℝ ℂ variationBasis).continuous.comp
    ((chartCube_contDiff U).continuous_fderiv (by decide))

theorem faceCurrent_contDiff (U : SmoothSU3 VariationChart) (r : ℝ) (i : Fin 3) :
    ContDiff ℝ 1 (faceCurrent U r i) :=
  (cartanDensity_contDiff_one U _ _ _).comp (contDiff_const.prodMk contDiff_id)

theorem faceCurrent_partial (U : SmoothSU3 VariationChart) (r : ℝ) (i : Fin 3) (x : Space3) :
    dC (faceCurrent U r i) x (spaceBasis i) =
      dC (cartanDensity U variationBasis (liftBasis (i+1)) (liftBasis (i+2))) (r,x) (liftBasis i) := by
  let f := cartanDensity U variationBasis (liftBasis (i+1)) (liftBasis (i+2))
  let L : Space3 →L[ℝ] VariationChart := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
  have hL : HasFDerivAt (fun y : Space3 => (r,y)) L x :=
    (hasFDerivAt_const r x).prodMk (hasFDerivAt_id x)
  have hf : DifferentiableAt ℝ f (r,x) :=
    (cartanDensity_contDiff_one U _ _ _).differentiable (by decide) (r,x)
  change fderiv ℝ (f ∘ fun y : Space3 => (r,y)) x (spaceBasis i) =
    fderiv ℝ f (r,x) (liftBasis i)
  rw [(hf.hasFDerivAt.comp x hL).fderiv]
  rfl

theorem chartVariation_divergence (U : SmoothSU3 VariationChart) (r : ℝ) (x : Space3) :
    chartVariation U (r,x) = 3 * ∑ i : Fin 3, dC (faceCurrent U r i) x (spaceBasis i) := by
  unfold chartVariation chartCube
  rw [wessZumino_pointwise_exact,Fin.sum_univ_three]
  rw [faceCurrent_partial,faceCurrent_partial,faceCurrent_partial]
  rfl

/-- The exact first-variation density integrates to the oriented
six-face flux. No missing edge term is imposed by hypothesis. -/
theorem chartVariation_stokes_box (U : SmoothSU3 VariationChart) (r : ℝ)
    (a b : Space3) (hab : a ≤ b) :
    (∫ x in Icc a b, chartVariation U (r,x)) = 3 * boundaryFlux U r a b := by
  let f := faceCurrent U r
  have hC (i : Fin 3) : ContDiff ℝ 1 (f i) := faceCurrent_contDiff U r i
  have hi : IntegrableOn (fun x => ∑ i : Fin 3, dC (f i) x (spaceBasis i)) (Icc a b) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply Continuous.continuousOn
    apply continuous_finsetSum _ (fun i _ => ?_)
    exact (ContinuousLinearMap.apply ℝ ℂ (spaceBasis i)).continuous.comp
      ((hC i).continuous_fderiv (by decide))
  have he := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    a b hab f (fun i x => fderiv ℝ (f i) x) ∅ Set.countable_empty
      (fun i => (hC i).continuous.continuousOn)
      (fun x _ i => ((hC i).differentiable (by decide) x).hasFDerivAt) hi
  unfold boundaryFlux
  simp_rw [chartVariation_divergence]
  rw [integral_const_mul]
  exact congrArg (fun z : ℂ => 3*z) he

noncomputable def boxWZ (U : SmoothSU3 VariationChart) (a b : Space3) (r : ℝ) : ℂ :=
  ∫ x in Icc a b, chartCube U (r,x)

/-- Derivative of the actual integrated local WZ functional. The
parameter derivative is dominated using a compact parameter–box
product, then the verified chart divergence theorem applies. -/
theorem boxWZ_hasDerivAt (U : SmoothSU3 VariationChart) (a b : Space3)
    (hab : a ≤ b) (r : ℝ) :
    HasDerivAt (boxWZ U a b) (3 * boundaryFlux U r a b) r := by
  let μ : Measure Space3 := volume.restrict (Icc a b)
  let K := Icc (r-1) (r+1) ×ˢ Icc a b
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hK.bddAbove_image ((chartVariation_continuous U).norm.continuousOn)
  have hi : Integrable (fun _ : Space3 => M) μ :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
  have hF : Integrable (fun x => chartCube U (r,x)) μ :=
    (((chartCube_contDiff U).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc)
  have hF' : AEStronglyMeasurable (fun x => chartVariation U (r,x)) μ :=
    ((chartVariation_continuous U).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => chartCube U (t,x)) (F' := fun t x => chartVariation U (t,x))
    (s := Ioo (r-1) (r+1)) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall (fun _ =>
      ((chartCube_contDiff U).continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    hF hF' ?_ hi ?_).2
  · rw [chartVariation_stokes_box U r a b hab] at hD
    exact hD
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))] with x hx
    intro t ht
    exact hM ⟨(t,x),⟨⟨ht.1.le,ht.2.le⟩,hx⟩,rfl⟩
  · filter_upwards with x
    intro t _
    have hct := ((chartCube_contDiff U).differentiable (by decide) (t,x)).hasFDerivAt
    have hd : HasDerivAt (fun y : ℝ => (y,x)) variationBasis t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact hct.comp_hasDerivAt t hd

end SAQG.Foundation.WessZumino
