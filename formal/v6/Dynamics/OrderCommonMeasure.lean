import Dynamics.OrderPhysicalOrder
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The joint actual physical clock-and-resolved-time measure, then
the manuscript's single positive common density. Offering an explicit
measure (not only pointwise expectations) makes the coefficient
identification and moment comparison use literally the same law. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

abbrev MeasuredClockPair := (ℝ×ℝ)×(ℝ×ℝ)

def measuredClockLaw (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (r : ℝ×ℝ) : Measure MeasuredClockPair :=
  ((measuredTimeLaw S hr hs (r.2*(1-r.1))).prod (measuredTimeLaw S hr hs (r.2*r.1))).map
    (fun q => (r,q))

theorem measuredClockLaw_measurable (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) : Measurable (measuredClockLaw S hr hs) := by
  rw [Measure.measurable_measure]
  intro s Hs
  let G := s.indicator (fun _ : MeasuredClockPair => (1:ℝ≥0∞))
  have hG : Measurable G := measurable_const.indicator Hs
  have H := actualTwoLegExpectation_measurable S hr hs
    (fun r : ℝ×ℝ => r.2*(1-r.1)) (fun r : ℝ×ℝ => r.2*r.1) G (by fun_prop) (by fun_prop) hG
  have hE (r : ℝ×ℝ) : measuredClockLaw S hr hs r s =
      actualTwoLegExpectation S hr hs (r.2*(1-r.1)) (r.2*r.1) (fun q => G (r,q)) := by
    let f := fun q : ℝ×ℝ => (r,q)
    have hf : Measurable f := measurable_const.prodMk measurable_id
    let η := (measuredTimeLaw S hr hs (r.2*(1-r.1))).prod (measuredTimeLaw S hr hs (r.2*r.1))
    change η.map f s = ∫⁻ q, G (f q) ∂η
    rw [← lintegral_map hG hf]
    unfold G
    rw [lintegral_indicator_const Hs] <;> simp
  simp_rw [hE]
  exact H

def measuredJointClockMeasure (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) : Measure MeasuredClockPair :=
  (parameterMeasure.prod ringTime).bind (measuredClockLaw S hr hs)

def measuredCommonDensity (S : SpectralPort ι) (c : ℝ) (r : MeasuredClockPair) : ℝ≥0∞ :=
  measuredTimeWeight S c r.1.2 * ENNReal.ofReal ((r.2.1+r.2.2)⁻¹)

def measuredCommonMeasure (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c : ℝ) : Measure MeasuredClockPair :=
  (measuredJointClockMeasure S hr hs).withDensity (measuredCommonDensity S c)

theorem measuredCommonDensity_measurable (S : SpectralPort ι) (c : ℝ) :
    Measurable (measuredCommonDensity S c) := by
  unfold measuredCommonDensity measuredTimeWeight properTimeTwoLeg
  fun_prop

theorem measuredJointClock_lintegral (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (F : MeasuredClockPair → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r, F r ∂measuredJointClockMeasure S hr hs) =
      ∫⁻ u, ∫⁻ T, actualTwoLegExpectation S hr hs (T*(1-u)) (T*u) (fun q => F ((u,T),q))
        ∂ringTime ∂parameterMeasure := by
  unfold measuredJointClockMeasure
  rw [Measure.lintegral_bind (m:=parameterMeasure.prod ringTime) (μ:=measuredClockLaw S hr hs) (f:=F)
    (measuredClockLaw_measurable S hr hs).aemeasurable hF.aemeasurable]
  let G := fun r : ℝ×ℝ => actualTwoLegExpectation S hr hs (r.2*(1-r.1)) (r.2*r.1)
    (fun q => F (r,q))
  have hG : Measurable G :=
    actualTwoLegExpectation_measurable S hr hs (fun r : ℝ×ℝ => r.2*(1-r.1))
      (fun r => r.2*r.1) F (by fun_prop) (by fun_prop) hF
  have hEq (r : ℝ×ℝ) : (∫⁻ q, F q ∂measuredClockLaw S hr hs r) = G r := by
    unfold measuredClockLaw G actualTwoLegExpectation
    have hm : Measurable (fun q : ℝ×ℝ => (r,q)) := measurable_const.prodMk measurable_id
    exact lintegral_map hF hm
  simp_rw [hEq]
  exact lintegral_prod G hG.aemeasurable

theorem measuredCommon_lintegral (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c : ℝ) (F : MeasuredClockPair → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r, F r ∂measuredCommonMeasure S hr hs c) =
      ∫⁻ u, ∫⁻ T, measuredTimeWeight S c T *
        actualTwoLegExpectation S hr hs (T*(1-u)) (T*u)
          (fun q => ENNReal.ofReal ((q.1+q.2)⁻¹)*F ((u,T),q))
        ∂ringTime ∂parameterMeasure := by
  unfold measuredCommonMeasure
  have hW := measuredCommonDensity_measurable S c
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hF,measuredJointClock_lintegral S hr hs _ (hW.mul hF)]
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro T
  unfold actualTwoLegExpectation
  change (∫⁻ q, (measuredTimeWeight S c T*ENNReal.ofReal ((q.1+q.2)⁻¹))*F ((u,T),q) ∂_) = _
  simp_rw [mul_assoc]
  have hq : Measurable (fun q : ℝ×ℝ => ENNReal.ofReal ((q.1+q.2)⁻¹)*F ((u,T),q)) :=
    (by fun_prop : Measurable (fun q : ℝ×ℝ => ENNReal.ofReal ((q.1+q.2)⁻¹))).mul
      (hF.comp (measurable_const.prodMk measurable_id))
  exact lintegral_const_mul _ hq

#print axioms measuredClockLaw_measurable
#print axioms measuredCommon_lintegral
end SAQG.Full.Dynamics
