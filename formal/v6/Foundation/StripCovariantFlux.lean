import Foundation.StripIntegral

/-! A true strip charge balance in a supplied SU(3) spatial
parallel frame. The frame equation is d_s G G⁻¹=Ad_G A_s;
one may separately impose/prove A'_t=K(t). On a curved strip the
temporal frame defect yields an explicit extra commutator integral. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

noncomputable def stripInFrame (G : SmoothSU3 StripPoint) (F : StripPoint → Mat3) : StripPoint → Mat3 :=
  fun x => vectorAd G x (F x)

theorem stripInFrame_contDiff (G : SmoothSU3 StripPoint) (F : StripPoint → Mat3) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (stripInFrame G F) :=
  (((G.smooth.of_le (by decide)).mul hF).mul ((invField_smooth G).of_le (by decide)))

noncomputable def stripCovariantDiv (A : ChartConnection StripPoint) (ρ j : StripPoint → Mat3)
    (x : StripPoint) : Mat3 := covD A ρ x stripTime + covD A j x stripSpace

theorem stripCovariantDiv_frame (G : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (ρ j : StripPoint → Mat3) (x : StripPoint) (hρ : DifferentiableAt ℝ ρ x)
    (hj : DifferentiableAt ℝ j x) :
    stripCovariantDiv (gaugeConnection G A) (stripInFrame G ρ) (stripInFrame G j) x =
      vectorAd G x (stripCovariantDiv A ρ j x) := by
  unfold stripCovariantDiv stripInFrame
  rw [vectorGauge_covD G A ρ x stripTime hρ,vectorGauge_covD G A j x stripSpace hj,vectorAd_add]

def IsSpatialParallelFrame (G : SmoothSU3 StripPoint) (A : ChartConnection StripPoint) (l r : ℝ) : Prop :=
  ∀ (t s : ℝ), s ∈ Icc l r →
    gaugeRightCurrent G (t,s) stripSpace = vectorAd G (t,s) (A (t,s) stripSpace)

theorem spatialParallelFrame_Aspace_zero (G : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (l r : ℝ) (hg : IsSpatialParallelFrame G A l r) (t s : ℝ) (hs : s ∈ Icc l r) :
    gaugeConnection G A (t,s) stripSpace = 0 := by
  unfold gaugeConnection
  rw [hg t s hs,sub_self]

noncomputable def stripParallelDefect (G : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (K : ℝ → Mat3) (ρ : StripPoint → Mat3) (x : StripPoint) : Mat3 :=
  comm (gaugeConnection G A x stripTime-K x.1) (stripInFrame G ρ x)

theorem stripParallelDefect_slice_continuous (G : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (hA : Continuous (fun x => A x stripTime)) (K : ℝ → Mat3)
    (ρ : StripPoint → Mat3) (hρ : ContDiff ℝ 1 ρ) (t : ℝ) :
    Continuous (fun s => stripParallelDefect G A K ρ (t,s)) := by
  have hC : Continuous (fun x => vectorAd G x (A x stripTime)) :=
    (G.smooth.continuous.mul hA).mul (invField_smooth G).continuous
  have hT : Continuous (fun s => gaugeConnection G A (t,s) stripTime-K t) :=
    ((hC.sub (gaugeRightCurrent_contDiff_one G stripTime).continuous).comp
      (continuous_const.prodMk continuous_id)).sub continuous_const
  have hJ : Continuous (fun s => stripInFrame G ρ (t,s)) :=
    (stripInFrame_contDiff G ρ hρ).continuous.comp (continuous_const.prodMk continuous_id)
  exact (hT.mul hJ).sub (hJ.mul hT)

theorem strip_frame_point_balance (G : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (K : ℝ → Mat3) (ρ j : StripPoint → Mat3) (hρ : ContDiff ℝ 1 ρ) (hj : ContDiff ℝ 1 j)
    (l r t s : ℝ) (hg : IsSpatialParallelFrame G A l r) (hs : s ∈ Icc l r)
    (hdiv : stripCovariantDiv A ρ j (t,s) = 0) :
    stripDt (stripInFrame G ρ) (t,s) =
      -comm (K t) (stripInFrame G ρ (t,s)) - stripDs (stripInFrame G j) (t,s) -
        stripParallelDefect G A K ρ (t,s) := by
  have h := stripCovariantDiv_frame G A ρ j (t,s) (hρ.differentiable (by decide) (t,s))
    (hj.differentiable (by decide) (t,s))
  rw [hdiv] at h
  have hAs := spatialParallelFrame_Aspace_zero G A l r hg t s hs
  unfold stripCovariantDiv covD at h
  rw [hAs] at h
  unfold stripDt stripDs stripParallelDefect
  simp only [comm,vectorAd,zero_mul,mul_zero,sub_zero,add_zero] at h ⊢
  have h0 : dM (stripInFrame G ρ) (t,s) stripTime +
      ((gaugeConnection G A (t,s) stripTime * stripInFrame G ρ (t,s) -
        stripInFrame G ρ (t,s) * gaugeConnection G A (t,s) stripTime) +
        dM (stripInFrame G j) (t,s) stripSpace) = 0 := by simpa only [add_assoc] using h
  rw [eq_neg_of_add_eq_zero_left h0]
  noncomm_ring

/-- Covariant charge balance with an explicit curvature/frame
defect. All widths, endpoint evaluations, and derivatives are actual
(one-dimensional Bochner integrals and FTC), not finite proxies. -/
theorem stripParallel_charge_balance (G : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (K : ℝ → Mat3) (ρ j : StripPoint → Mat3) (hρ : ContDiff ℝ 1 ρ) (hj : ContDiff ℝ 1 j)
    (hA : Continuous (fun x => A x stripTime)) (l r t : ℝ) (hlr : l ≤ r)
    (hg : IsSpatialParallelFrame G A l r)
    (hdiv : ∀ s ∈ Icc l r, stripCovariantDiv A ρ j (t,s) = 0) :
    HasDerivAt (stripIntegral (stripInFrame G ρ) l r)
      (stripInFrame G j (t,l) - stripInFrame G j (t,r) -
        comm (K t) (stripIntegral (stripInFrame G ρ) l r t) -
        stripIntegral (stripParallelDefect G A K ρ) l r t) t := by
  have hFρ := stripInFrame_contDiff G ρ hρ
  have hFj := stripInFrame_contDiff G j hj
  have hTime := stripIntegral_time_hasDerivAt _ hFρ l r t hlr
  have hiC : IntervalIntegrable (fun s => comm (K t) (stripInFrame G ρ (t,s))) volume l r :=
    ((stripCommCLM (K t)).continuous.comp
      (hFρ.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable l r
  have hiS := stripIntervalIntegrable (stripDs (stripInFrame G j)) (stripDs_continuous _ hFj) l r t
  have hiR : IntervalIntegrable (fun s => stripParallelDefect G A K ρ (t,s)) volume l r :=
    (stripParallelDefect_slice_continuous G A hA K ρ hρ t).intervalIntegrable l r
  have hiNeg : IntervalIntegrable (fun s => -comm (K t) (stripInFrame G ρ (t,s))) volume l r := hiC.neg
  have he : stripIntegral (stripDt (stripInFrame G ρ)) l r t =
      ∫ s in l..r, -comm (K t) (stripInFrame G ρ (t,s)) - stripDs (stripInFrame G j) (t,s) -
        stripParallelDefect G A K ρ (t,s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hlr] at hs
    exact strip_frame_point_balance G A K ρ j hρ hj l r t s hg hs (hdiv s hs)
  have hiL : IntervalIntegrable (fun s => -comm (K t) (stripInFrame G ρ (t,s)) -
      stripDs (stripInFrame G j) (t,s)) volume l r := hiNeg.sub hiS
  rw [he,intervalIntegral.integral_sub hiL hiR,
    intervalIntegral.integral_sub hiNeg hiS,intervalIntegral.integral_neg] at hTime
  change HasDerivAt _ (-stripIntegral (fun x => comm (K t) (stripInFrame G ρ x)) l r t -
    stripIntegral (stripDs (stripInFrame G j)) l r t -
    stripIntegral (stripParallelDefect G A K ρ) l r t) t at hTime
  rw [stripIntegral_const_comm _ hFρ.continuous,stripIntegral_spatial_FTC _ hFj] at hTime
  convert hTime using 1 <;> abel

theorem stripParallel_charge_balance_common_time (G : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (K : ℝ → Mat3) (ρ j : StripPoint → Mat3) (hρ : ContDiff ℝ 1 ρ) (hj : ContDiff ℝ 1 j)
    (hA : Continuous (fun x => A x stripTime)) (l r t : ℝ) (hlr : l ≤ r)
    (hg : IsSpatialParallelFrame G A l r)
    (hCommon : ∀ s ∈ Icc l r, gaugeConnection G A (t,s) stripTime = K t)
    (hdiv : ∀ s ∈ Icc l r, stripCovariantDiv A ρ j (t,s) = 0) :
    HasDerivAt (stripIntegral (stripInFrame G ρ) l r)
      (stripInFrame G j (t,l) - stripInFrame G j (t,r) -
        comm (K t) (stripIntegral (stripInFrame G ρ) l r t)) t := by
  have h := stripParallel_charge_balance G A K ρ j hρ hj hA l r t hlr hg hdiv
  have he : stripIntegral (stripParallelDefect G A K ρ) l r t = 0 := by
    calc
      _ = ∫ _ in l..r, (0 : Mat3) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hlr] at hs
        simp [stripParallelDefect,hCommon s hs,comm]
      _ = 0 := by simp
  rw [he,sub_zero] at h
  exact h

noncomputable def actualStripDensity (U : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (c : Sym2 ℝ) (w : ℝ) : StripPoint → Mat3 := fun x => localFaceCharge U A c w stripTime stripSpace x

noncomputable def actualStripFlux (U : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (c : Sym2 ℝ) (w : ℝ) : StripPoint → Mat3 :=
  fun x => localFaceCharge U A (swapFaceCoefficients c) (-w) stripSpace stripTime x

/-- The sources here literally are the verified gauged compact face
action sources, conditional on the compact equation on this strip. -/
theorem actualOnShell_strip_charge_balance (U G : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (K : ℝ → Mat3) (c : Sym2 ℝ) (w l r t : ℝ) (hlr : l ≤ r)
    (hρ : ContDiff ℝ 1 (actualStripDensity U A c w)) (hj : ContDiff ℝ 1 (actualStripFlux U A c w))
    (hA : Continuous (fun x => A x stripTime)) (hg : IsSpatialParallelFrame G A l r)
    (hCommon : ∀ s ∈ Icc l r, gaugeConnection G A (t,s) stripTime = K t)
    (hat : ∀ s ∈ Icc l r, DifferentiableAt ℝ (fun x => A x stripTime) (t,s))
    (has : ∀ s ∈ Icc l r, DifferentiableAt ℝ (fun x => A x stripSpace) (t,s))
    (hE : ∀ s ∈ Icc l r, localCompactFieldCoefficient U A c w (t,s) stripTime stripSpace = 0) :
    HasDerivAt (stripIntegral (stripInFrame G (actualStripDensity U A c w)) l r)
      (stripInFrame G (actualStripFlux U A c w) (t,l) -
        stripInFrame G (actualStripFlux U A c w) (t,r) -
        comm (K t) (stripIntegral (stripInFrame G (actualStripDensity U A c w)) l r t)) t := by
  apply stripParallel_charge_balance_common_time G A K _ _ hρ hj hA l r t hlr hg hCommon
  intro s hs
  exact localConnection_conserved_onShell U A c w (t,s) stripTime stripSpace
    (hat s hs) (has s hs) (hE s hs)

end SAQG.Foundation.WessZumino
