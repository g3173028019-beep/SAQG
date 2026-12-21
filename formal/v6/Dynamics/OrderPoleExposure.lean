import Dynamics.OrderPoleRadial
import Dynamics.OrderPolePositive
import Dynamics.PairExposure

/-! Exact left-hand order after integrating all of the original
endpoint exposure rectangle and reinstating the source coefficient.
This branch does not use the unresolved midpoint law. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

def poleExposureKernel (S : SpectralPort ι) (M x a b z : ℝ) : ℝ :=
  M/(32*Real.pi^2)*z*
    (∫ q, actualPoleRadial S (x+q.1+q.2) z ∂exposureMeasure a b)

theorem poleExposure_measurable (S : SpectralPort ι) (x z : ℝ) :
    Measurable (fun q : ℝ×ℝ => actualPoleRadial S (x+q.1+q.2) z) := by
  let A := fun p : ((ℝ×ℝ)×ℝ)×ℝ => x+p.1.1.1+p.1.1.2
  let B := fun p : ((ℝ×ℝ)×ℝ)×ℝ => p.2+parameterFraction p.1.2*z
  have hA : Measurable A := by unfold A; fun_prop
  have hB : Measurable B := by unfold B parameterFraction; fun_prop
  have hF : Measurable (fun p => (compressedPort S.dynamics (A p) (B p))^2) :=
    ((measurable_compressed S.dynamics).comp (hA.prodMk hB)).pow_const _
  exact hF.stronglyMeasurable.integral_prod_right'.integral_prod_right'.measurable

theorem physicalExposureMeasure_ne_zero (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    exposureMeasure a b ≠ 0 := by
  intro h
  have hn : exposureMeasure a b univ = ENNReal.ofReal a * ENNReal.ofReal b := by
    unfold exposureMeasure
    rw [Measure.prod_apply MeasurableSet.univ]
    simp [Real.volume_Ioc,mul_comm]
  have hz : (0 : Measure (ℝ×ℝ)) univ = 0 := by simp
  rw [h,hz] at hn
  exact (ENNReal.mul_pos_iff.2 ⟨ENNReal.ofReal_pos.2 ha,ENNReal.ofReal_pos.2 hb⟩).ne' hn.symm

theorem actual_exposure_pole_lt_pair (S : SpectralPort ι) (hs : baseVisibleSpread S)
    (M x a b δ z : ℝ) (hM : 0 < M) (hx : 0 ≤ x)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hz : 0 < z)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    poleExposureKernel S M x a b z < pairKernelZ S.dynamics M x a b z := by
  let μ := exposureMeasure a b
  let f := fun q : ℝ×ℝ => actualPoleRadial S (x+q.1+q.2) z
  let g := loadedExposureResponse S x δ z hd hg
  have hr : ∀ᵐ q ∂μ, 0 ≤ x+q.1+q.2 := by
    filter_upwards [exposure_support_inner a b] with q hq
    linarith [hq.1.1,hq.2.1]
  have hfg : ∀ᵐ q ∂μ, f q < g q := by
    filter_upwards [hr] with q hq
    unfold f g loadedExposureResponse
    rw [dite_eq_left hq]
    exact actualPoleRadial_lt_pair S _ δ z hq hd hz hg hs
  have hgI : Integrable g μ := loaded_exposure_response_integrable S x a b δ z hx hd hg hz.le
  have hfI : Integrable f μ := by
    refine hgI.mono' (poleExposure_measurable S x z).aestronglyMeasurable ?_
    filter_upwards [hfg] with q hq
    have hn : 0 ≤ f q := integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    rw [Real.norm_of_nonneg hn]
    exact hq.le
  have hS : Function.support (fun q => g q-f q) =ᵐ[μ] univ := by
    filter_upwards [hfg] with q hq
    simp [Function.mem_support,(sub_pos.2 hq).ne']
  have hPos : 0 < ∫ q, (g q-f q) ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae
      (hfg.mono (fun _ h => (sub_pos.2 h).le)) (hgI.sub hfI)).2
      (by rw [measure_congr hS]; exact Measure.measure_univ_pos.2 (physicalExposureMeasure_ne_zero a b ha hb))
  rw [integral_sub hgI hfI] at hPos
  have hO : (∫ q, f q ∂μ) < ∫ q, g q ∂μ := sub_pos.1 hPos
  rw [loaded_exposure_response S M x a b δ z hx hd hg hz.le]
  unfold poleExposureKernel
  rw [mul_comm z (M/(32*Real.pi^2))]
  exact mul_lt_mul_of_pos_left hO (by positivity)

theorem actual_exposure_pole_pos (S : SpectralPort ι) (hs : baseVisibleSpread S)
    (M x a b δ z : ℝ) (hM : 0 < M) (hx : 0 ≤ x)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hz : 0 < z)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    0 < poleExposureKernel S M x a b z := by
  let μ := exposureMeasure a b
  let f := fun q : ℝ×ℝ => actualPoleRadial S (x+q.1+q.2) z
  let g := loadedExposureResponse S x δ z hd hg
  have hr : ∀ᵐ q ∂μ, 0 ≤ x+q.1+q.2 := by
    filter_upwards [exposure_support_inner a b] with q hq
    linarith [hq.1.1,hq.2.1]
  have hf₀ : ∀ᵐ q ∂μ, 0 < f q := by
    filter_upwards [hr] with q hq
    unfold f
    rw [actualPoleRadial_eq_time S _ δ z hq hd hz.le hg]
    exact actualPoleTime_positive _ δ z hd hz.le (loaded_gap S _ δ hq hg)
  have hfg : ∀ᵐ q ∂μ, f q < g q := by
    filter_upwards [hr] with q hq
    unfold f g loadedExposureResponse
    rw [dite_eq_left hq]
    exact actualPoleRadial_lt_pair S _ δ z hq hd hz hg hs
  have hgI : Integrable g μ := loaded_exposure_response_integrable S x a b δ z hx hd hg hz.le
  have hfI : Integrable f μ := by
    refine hgI.mono' (poleExposure_measurable S x z).aestronglyMeasurable ?_
    filter_upwards [hfg,hf₀] with q hq hp
    rw [Real.norm_of_nonneg hp.le]
    exact hq.le
  have hS : Function.support f =ᵐ[μ] univ := by
    filter_upwards [hf₀] with q hq
    simp [Function.mem_support,hq.ne']
  have hPos : 0 < ∫ q, f q ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae (hf₀.mono (fun _ h => h.le)) hfI).2
      (by rw [measure_congr hS]; exact Measure.measure_univ_pos.2 (physicalExposureMeasure_ne_zero a b ha hb))
  unfold poleExposureKernel
  exact mul_pos (by positivity) hPos

theorem actual_exposure_displacement_pole_gt_pair (S : SpectralPort ι) (hs : baseVisibleSpread S)
    (M x a b δ z : ℝ) (hM : 0 < M) (hx : 0 ≤ x)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hz : 0 < z)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    (pairKernelZ S.dynamics M x a b z)⁻¹ < (poleExposureKernel S M x a b z)⁻¹ := by
  have hP := actual_exposure_pole_pos S hs M x a b δ z hM hx ha hb hd hz hg
  have h := actual_exposure_pole_lt_pair S hs M x a b δ z hM hx ha hb hd hz hg
  exact (inv_lt_inv₀ (hP.trans h) hP).2 h

#print axioms actual_exposure_displacement_pole_gt_pair
#print axioms actual_exposure_pole_lt_pair
end SAQG.Full.Dynamics
