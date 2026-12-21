import Dynamics.OrderTimeChart
import Mathlib.MeasureTheory.Measure.Prod

/-! A joint proper-time and probe-coordinate Tonelli interchange for
the actual law. The measure in the innermost integral is allowed to
vary with both physical clocks, but never with the probe coordinate. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

theorem orderChart_tonelli {E : Type*} [MeasurableSpace E] (μ : Measure E) [SFinite μ]
    (F : E × (ℝ×ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ e, ∫⁻ u, ∫⁻ T, F (e,(u,T)) ∂ringTime ∂parameterMeasure ∂μ) =
      ∫⁻ u, ∫⁻ T, ∫⁻ e, F (e,(u,T)) ∂μ ∂ringTime ∂parameterMeasure := by
  calc
    _ = ∫⁻ e, ∫⁻ q, F (e,q) ∂(parameterMeasure.prod ringTime) ∂μ := by
      apply lintegral_congr
      intro e
      exact (lintegral_prod _ (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
    _ = ∫⁻ q, ∫⁻ e, F (e,q) ∂μ ∂(parameterMeasure.prod ringTime) :=
      lintegral_lintegral_swap (f:=fun e q => F (e,q)) (by
        have he : Function.uncurry (fun e q => F (e,q)) = F := by
          funext r
          cases r
          rfl
        rw [he]
        exact hF.aemeasurable)
    _ = _ := lintegral_prod _ (hF.comp measurable_swap).lintegral_prod_right'.aemeasurable

theorem orderChart_weak_joint_transform {E : Type*} [MeasurableSpace E] (μ : Measure E) [SFinite μ]
    (S : SpectralPort ι) (hR : (schurGuideR S).PosDef) (hs : baseVisibleSpread S) (c : ℝ)
    (F : (E × (ℝ×ℝ)) × (ℝ×ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ e, ∫⁻ u, ∫⁻ T, measuredTimeWeight S c T *
      actualTwoLegExpectation S hR hs (T*(1-u)) (T*u) (fun q => F ((e,(u,T)),q))
      ∂ringTime ∂parameterMeasure ∂μ) =
      ∫⁻ u, ∫⁻ T, measuredTimeWeight S c T *
        actualTwoLegExpectation S hR hs (T*(1-u)) (T*u) (fun q =>
          ∫⁻ e, F ((e,(u,T)),q) ∂μ) ∂ringTime ∂parameterMeasure := by
  let H := fun e : E × (ℝ×ℝ) => measuredTimeWeight S c e.2.2 *
    actualTwoLegExpectation S hR hs (e.2.2*(1-e.2.1)) (e.2.2*e.2.1) (fun q => F (e,q))
  have hH : Measurable H := by
    refine Measurable.mul ?_ (actualTwoLegExpectation_measurable S hR hs _ _ F
      (by fun_prop) (by fun_prop) hF)
    unfold measuredTimeWeight properTimeTwoLeg
    fun_prop
  have h := orderChart_tonelli μ H hH
  change _ = (∫⁻ u, ∫⁻ T, ∫⁻ e, H (e,(u,T)) ∂μ ∂ringTime ∂parameterMeasure) at h
  rw [h]
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro T
  let K := fun eq : E × (ℝ×ℝ) => F ((eq.1,(u,T)),eq.2)
  have hK : Measurable K :=
    hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  let η := (measuredTimeLaw S hR hs (T*(1-u))).prod (measuredTimeLaw S hR hs (T*u))
  let w := measuredTimeWeight S c T
  have hm : Measurable (fun e => ∫⁻ q, K (e,q) ∂η) := hK.lintegral_prod_right'
  change (∫⁻ e, w * (∫⁻ q, K (e,q) ∂η) ∂μ) = w * ∫⁻ q, ∫⁻ e, K (e,q) ∂μ ∂η
  calc
    _ = w * (∫⁻ e, ∫⁻ q, K (e,q) ∂η ∂μ) := lintegral_const_mul w hm
    _ = _ := congrArg (fun z => w*z)
      (lintegral_lintegral_swap (f:=fun e q => K (e,q)) hK.aemeasurable)

theorem measuredTimeWeight_shifted_chart (S : SpectralPort ι)
    (hR : (schurGuideR S).PosDef) (hs : baseVisibleSpread S)
    (c T u A B z : ℝ) (hT : 0 ≤ T) (hu : u ∈ Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    properTimeTwoLeg (mix u (reciprocalMeasuredPort S A+c) (reciprocalMeasuredPort S B+c)+z) T =
      measuredTimeWeight S c T * actualTwoLegExpectation S hR hs (T*(1-u)) (T*u)
        (fun q => ENNReal.ofReal (Real.exp (-T*z)) *
          (laplaceFactor A q.1*laplaceFactor B q.2)) := by
  have ha : Measurable (laplaceFactor A) := by unfold laplaceFactor; fun_prop
  have hb : Measurable (laplaceFactor B) := by unfold laplaceFactor; fun_prop
  have hX : (actualTwoLegExpectation S hR hs (T*(1-u)) (T*u)
      (fun q => ENNReal.ofReal (Real.exp (-T*z)) * (laplaceFactor A q.1*laplaceFactor B q.2))) =
      ENNReal.ofReal (Real.exp (-T*z)) * actualTwoLegExpectation S hR hs (T*(1-u)) (T*u)
      (fun q => laplaceFactor A q.1*laplaceFactor B q.2) := by
    unfold actualTwoLegExpectation
    exact lintegral_const_mul _ ((ha.comp measurable_fst).mul (hb.comp measurable_snd))
  rw [hX,mul_left_comm _ _ (actualTwoLegExpectation S hR hs _ _ _),
    ← measuredTimeWeight_pair S hR hs c T u A B hT hu hA hB]
  unfold properTimeTwoLeg
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← mul_left_comm,← Real.exp_add]
  congr 2
  ring

#print axioms orderChart_tonelli
#print axioms orderChart_weak_joint_transform
#print axioms measuredTimeWeight_shifted_chart
end SAQG.Full.Dynamics
