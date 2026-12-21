import Dynamics.MixedPairBoundary
import Mathlib.MeasureTheory.Measure.ResolventTransform

/-! Holomorphy of the same finite physical transform off its reflected
spectral support. This is not a proof of the full inverse dispersion
relation, whose contour and zero classification are separate. -/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology MeasureTheory
namespace SAQG.Full.Dynamics

def pairComplexDomain (P : PositiveShearMeasure) : Set ℂ :=
  {z | -z ∉ (algebraMap ℝ ℂ) '' P.mu.support}

theorem pairComplexDomain_open (P : PositiveShearMeasure) : IsOpen (pairComplexDomain P) := by
  have hc : IsClosed ((algebraMap ℝ ℂ) '' P.mu.support) :=
    ((algebraMap_isometry ℝ ℂ).isClosedEmbedding.isClosed_iff_image_isClosed).1
      Measure.isClosed_support
  have H : pairComplexDomain P = (fun z : ℂ => -z) ⁻¹' ((algebraMap ℝ ℂ) '' P.mu.support)ᶜ := rfl
  rw [H]
  exact hc.isOpen_compl.preimage continuous_neg

theorem pairComplexDomain_of_im_ne_zero (P : PositiveShearMeasure) (z : ℂ) (hz : z.im ≠ 0) :
    z ∈ pairComplexDomain P := by
  rintro ⟨t,ht,he⟩
  apply hz
  have H := congrArg Complex.im he
  simpa using H.symm

theorem pairComplexDomain_of_gap (P : PositiveShearMeasure) (z : ℂ) (hz : -P.minGap < z.re) :
    z ∈ pairComplexDomain P := by
  rintro ⟨t,ht,he⟩
  have hS := Measure.support_subset_of_isClosed (μ:=P.mu) isClosed_Ici P.gap ht
  have H := congrArg Complex.re he
  change t = -z.re at H
  change P.minGap ≤ t at hS
  linarith

def pairComplexFactor (P : PositiveShearMeasure) (M : ℝ) (z : ℂ) : ℂ :=
  ((M/(32*Real.pi^2):ℝ):ℂ) * ((P.mu.real univ : ℝ) - z * resolventTransform P.mu (-z))

theorem pairComplexFactor_decompose (P : PositiveShearMeasure) (M : ℝ) (z : ℂ)
    (hz : z ∈ pairComplexDomain P) :
    pairResponseComplex P M z = z * pairComplexFactor P M z := by
  have := P.finite
  have hz' : -z ∉ (algebraMap ℝ ℂ) '' P.mu.support := hz
  have hR := integrable_resolvent (A:=ℂ) (μ:=P.mu) hz'
  have he (t : ℝ) : resolvent (-z) t = ((t:ℂ)+z)⁻¹ := by
    unfold resolvent
    rw [Ring.inverse_eq_inv']
    change ((t:ℂ)- -z)⁻¹ = _
    rw [sub_neg_eq_add]
  have hI : Integrable (fun t : ℝ => ((t:ℂ)+z)⁻¹) P.mu :=
    hR.congr (ae_of_all _ he)
  have hEq : (∫ t : ℝ, (t:ℂ)/((t:ℂ)+z) ∂P.mu) =
      (P.mu.real univ : ℝ) - z * resolventTransform P.mu (-z) := by
    calc
      _ = ∫ t : ℝ, 1 - z * ((t:ℂ)+z)⁻¹ ∂P.mu := by
        refine integral_congr_ae ?_
        filter_upwards [Measure.support_mem_ae (μ:=P.mu)] with t ht
        have hn : (t:ℂ)+z ≠ 0 := by
          intro hzero
          apply hz'
          exact ⟨t,ht,eq_neg_of_add_eq_zero_left hzero⟩
        field_simp
        ring
      _ = _ := by
        rw [integral_sub (integrable_const _) (hI.const_mul _),integral_const_mul,
          integral_const,Complex.real_smul,mul_one,resolventTransform_apply]
        refine congrArg (fun v : ℂ => (P.mu.real univ : ℝ) - z*v) ?_
        exact integral_congr_ae (ae_of_all _ (fun t => (he t).symm))
  unfold pairResponseComplex pairComplexFactor
  rw [hEq,mul_assoc]

theorem pairComplexFactor_analytic (P : PositiveShearMeasure) (M : ℝ) :
    AnalyticOn ℂ (pairComplexFactor P M) (pairComplexDomain P) := by
  have := P.finite
  have A := analyticOn_resolventTransform (μ:=P.mu) (𝕜:=ℝ)
  have B : AnalyticOn ℂ (fun z => resolventTransform P.mu (-z)) (pairComplexDomain P) :=
    A.comp analyticOn_id.neg (fun z hz => hz)
  exact analyticOn_const.mul (analyticOn_const.sub (analyticOn_id.mul B))

theorem pairResponseComplex_analytic (P : PositiveShearMeasure) (M : ℝ) :
    AnalyticOn ℂ (pairResponseComplex P M) (pairComplexDomain P) :=
  (analyticOn_id.mul (pairComplexFactor_analytic P M)).congr
    (fun z hz => pairComplexFactor_decompose P M z hz)

theorem pairComplexFactor_zero (P : PositiveShearMeasure) (M : ℝ) :
    pairComplexFactor P M 0 = ((M/(32*Real.pi^2) * P.mu.real univ : ℝ):ℂ) := by
  unfold pairComplexFactor
  push_cast
  simp

#print axioms pairComplexFactor_decompose
#print axioms pairResponseComplex_analytic
end SAQG.Full.Dynamics
