import Dynamics.RingHeatTrace
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Equality of the actual signed exponential trace and the same
positive mixed heat measure used in the verified ring pressure.
The only domain requirement for this connection is that the original
rank-one loading stay on its nonnegative physical rectangle. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem axialGapKernel_response (S : SpectralPort ι) (B : ℝ) (c : LoadRange B) (t : ℝ) :
    (∫ y, Real.exp (-t*y) ∂axialGapKernel S B c) = loadedHeatResponse S t c.val := by
  let P := loadedPort S c.val c.property.1
  let m := P.mass
  let f := fun (ij : ι×ι) (u : ℝ) => Real.exp (-t*mix u (m ij.1) (m ij.2))
  let W := fun (ij : ι×ι) => loadedPairWeight S c.val c.property.1 ij.1 ij.2
  have hi (ij : ι×ι) : IntervalIntegrable (f ij) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold f mix
    fun_prop
  have hm (ij : ι×ι) : Integrable (f ij) parameterMeasure := by
    unfold parameterMeasure
    exact (hi ij).1
  have hn (ij : ι×ι) : 0 ≤ᵐ[parameterMeasure] f ij :=
    ae_of_all _ (fun _ => (Real.exp_pos _).le)
  have hW (ij : ι×ι) : 0 ≤ W ij := loadedPairWeight_nonneg S _ _ _ _
  have h (ij : ι×ι) : ENNReal.ofReal (W ij) * (∫⁻ u, ENNReal.ofReal (f ij u) ∂parameterMeasure)
      = ENNReal.ofReal (W ij*(∫ u in (0:ℝ)..1, f ij u)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hm ij) (hn ij)]
    rw [← ENNReal.ofReal_mul (hW ij),intervalIntegral.integral_of_le zero_le_one]
    rfl
  have hCoef (ij : ι×ι) : 0 ≤ W ij * (∫ u in (0:ℝ)..1, f ij u) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact mul_nonneg (hW ij) (integral_nonneg (fun _ => (Real.exp_pos _).le))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => (Real.exp_pos _).le)) (by fun_prop),
    axialGapKernel_laplace]
  change (∑ ij : ι×ι, ENNReal.ofReal (W ij)*(∫⁻ u, ENNReal.ofReal (f ij u) ∂parameterMeasure)).toReal = _
  simp_rw [h,← ENNReal.ofReal_sum_of_nonneg (fun ij _ => hCoef ij)]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun ij _ => hCoef ij))]
  rw [loadedHeatResponse_expanded S t c.val c.property.1]
  change (∑ ij, W ij * ∫ u in (0:ℝ)..1, f ij u) =
    ∫ u in (0:ℝ)..1, (∑ i, P.p i*Real.exp (-((1-u)*t)*m i)) *
      (∑ j, P.p j*Real.exp (-(u*t)*m j))
  have he (u : ℝ) : (∑ i, P.p i*Real.exp (-((1-u)*t)*m i)) *
      (∑ j, P.p j*Real.exp (-(u*t)*m j)) = ∑ ij, W ij*f ij u := by
    rw [← Finset.univ_product_univ,Finset.sum_product]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    unfold W f loadedPairWeight m mix
    rw [show -t*((1-u)*P.mass i+u*P.mass j) =
      -((1-u)*t)*P.mass i+(-(u*t))*P.mass j by ring,Real.exp_add]
    ring
  simp_rw [he,← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum]
  exact fun ij _ => (hi ij).const_mul _

theorem mixed_heat_trace_exposure (S : SpectralPort ι) (x a b δ t : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hg : ∀ i, δ ≤ S.mass i^2) :
    axialHeat S x a b t = ∫ u in (0:ℝ)..a, ∫ v in (0:ℝ)..b, loadedHeatResponse S t (x+u+v) := by
  let K := axialExposureGapKernel S x a b
  let μ := exposureMeasure a b
  letI : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hI := axialHeat_integrable_atom S x a b δ t ht hg
  change Integrable (fun y => Real.exp (-t*y)) (K ∘ₘ μ) at hI
  rw [Measure.comp_eq_comp_const_apply] at hI
  have he : (fun q : ℝ×ℝ => ∫ y, Real.exp (-t*y) ∂K q) =ᵐ[μ]
      fun q => loadedHeatResponse S t (x+q.1+q.2) := by
    filter_upwards [exposure_support_inner a b] with q hq
    unfold K axialExposureGapKernel
    rw [Kernel.comap_apply,axialGapKernel_response]
    have hl : x+q.1+q.2 ≤ max 0 (x+a+b) :=
      (show x+q.1+q.2 ≤ x+a+b by linarith [hq.1.2,hq.2.2]).trans (le_max_right _ _)
    have hh : 0 ≤ x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
    dsimp [clippedLoad]
    rw [min_eq_right hl,max_eq_right hh]
  have hJ : Integrable (fun q : ℝ×ℝ => loadedHeatResponse S t (x+q.1+q.2)) μ :=
    hI.integral_comp.congr he
  unfold axialHeat
  change (∫ y, Real.exp (-t*y) ∂(K ∘ₘ μ)) = _
  rw [Measure.comp_eq_comp_const_apply,Kernel.integral_comp hI,Kernel.const_apply]
  rw [integral_congr_ae he]
  unfold μ exposureMeasure at hJ ⊢
  rw [integral_prod _ hJ]
  simp_rw [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hb]

/-- Source len:pressure's Wₓ(t): the exact four matrix traces of the
same measured finite support, rather than a replacement heat ansatz. -/
theorem loadedHeatTrace4_eq_mixed_heat (S : SpectralPort ι) (x a b δ t : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hg : ∀ i, δ ≤ S.mass i^2) :
    loadedHeatTrace4 S t x a b = t^2*axialHeat S x a b t := by
  rw [loadedHeatTrace4_rectangular,mixed_heat_trace_exposure S x a b δ t hx ha hb ht hg]

#print axioms axialGapKernel_response
#print axioms loadedHeatTrace4_eq_mixed_heat
end SAQG.Full.Dynamics
