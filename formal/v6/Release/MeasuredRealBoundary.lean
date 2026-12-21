import Release.MeasuredTimelike
import Release.PrincipalValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Real lower-lip limit on the actual high clamped interval. The near
slope is derived from the same sampled masses, and the comparison to the
spacelike kernel is uniformly bounded. No released density is asserted. -/
namespace SAQG.Release.MeasuredRealBoundary
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.MeasuredTimelike
open scoped Topology ENNReal BigOperators MeasureTheory Interval
noncomputable section
set_option maxHeartbeats 1200000

private def edgePlus (U : ℝ) (ξ : ResolvedPair) : ℝ :=
  (boundedMass U ξ.1.1+boundedMass U ξ.1.2)^2
private def edgeMinus (U : ℝ) (ξ : ResolvedPair) : ℝ :=
  (boundedMass U ξ.1.1-boundedMass U ξ.1.2)^2

private theorem bounded_mass_sq {U : ℝ} (hU : 0 ≤ U) (y : ℝ) :
    (boundedMass U y)^2 ≤ U := by
  unfold boundedMass
  rw [Real.sq_sqrt (le_min hU (le_max_left _ _))]
  exact min_le_left _ _

private theorem edge_bounds {U : ℝ} (hU : 0 ≤ U) (ξ : ResolvedPair) :
    0 ≤ edgeMinus U ξ ∧ edgeMinus U ξ ≤ edgePlus U ξ ∧ edgePlus U ξ ≤ 4*U := by
  have hx := bounded_mass_sq hU ξ.1.1
  have hy := bounded_mass_sq hU ξ.1.2
  have hn : 0 ≤ boundedMass U ξ.1.1*boundedMass U ξ.1.2 :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  unfold edgePlus edgeMinus
  exact ⟨sq_nonneg _,by nlinarith,by nlinarith [sq_nonneg (boundedMass U ξ.1.1-boundedMass U ξ.1.2)]⟩

private def phaseSquare (A B t : ℝ) : ℝ := (1-A/t)*(1-B/t)
private def phaseSlope (A B t : ℝ) : ℝ := A/t^2*(1-B/t)+(1-A/t)*(B/t^2)
private def ratioSlope (U t : ℝ) (ξ : ResolvedPair) : ℝ :=
  -(phaseSlope (edgePlus U ξ) (edgeMinus U ξ) t)/
    (2*phaseSquare (edgePlus U ξ) (edgeMinus U ξ) t*
      Real.sqrt (phaseSquare (edgePlus U ξ) (edgeMinus U ξ) t))

private theorem factor_bounds {U t A : ℝ} (hU : 0 < U) (ht : 8*U < t)
    (hA₀ : 0 ≤ A) (hA₁ : A ≤ 4*U) : 1/2 ≤ 1-A/t ∧ 1-A/t ≤ 1 := by
  have ht₀ : 0 < t := by linarith
  have h : A/t ≤ 1/2 := (div_le_iff₀ ht₀).2 (by linarith)
  have h₀ := div_nonneg hA₀ ht₀.le
  exact ⟨by linarith,by linarith⟩

private theorem phase_deriv {A B t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (phaseSquare A B) (phaseSlope A B t) t := by
  have hInv := (hasDerivAt_id t).inv ht
  have hA := ((hInv.const_mul A).const_sub 1)
  have hB := ((hInv.const_mul B).const_sub 1)
  convert hA.mul hB using 1
  · funext y
    simp [phaseSquare,div_eq_mul_inv]
  · simp [phaseSlope,id_eq,div_eq_mul_inv]

theorem tailRatio_hasDerivAt {U t : ℝ} (hU : 0 < U) (ht : 8*U < t) (ξ : ResolvedPair) :
    HasDerivAt (fun s => tailRatio U s ξ) (ratioSlope U t ξ) t := by
  let A := edgePlus U ξ
  let B := edgeMinus U ξ
  have ht₀ : 0 < t := by linarith
  have hAB := edge_bounds hU.le ξ
  have hl := factor_bounds hU ht (hAB.1.trans hAB.2.1) hAB.2.2
  have hr := factor_bounds hU ht hAB.1 (hAB.2.1.trans hAB.2.2)
  have hp : 0 < phaseSquare A B t := mul_pos (by linarith [hl.1]) (by linarith [hr.1])
  have h := ((phase_deriv (A:=A) (B:=B) ht₀.ne').sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'
  change HasDerivAt (fun t : ℝ => (Real.sqrt (phaseSquare A B t))⁻¹) (ratioSlope U t ξ) t
  convert h using 1
  unfold ratioSlope
  change -phaseSlope A B t/(2*phaseSquare A B t*Real.sqrt (phaseSquare A B t)) = _
  have hsq := Real.sq_sqrt hp.le
  rw [hsq]
  field_simp [hp.ne',(Real.sqrt_pos.2 hp).ne']

theorem tailRatio_derivative_bound {U t : ℝ} (hU : 0 < U) (ht : 8*U < t) (ξ : ResolvedPair) :
    |ratioSlope U t ξ| ≤ 32*U/t^2 := by
  let A := edgePlus U ξ
  let B := edgeMinus U ξ
  have ht₀ : 0 < t := by linarith
  have hAB := edge_bounds hU.le ξ
  have hA₀ : 0 ≤ A := hAB.1.trans hAB.2.1
  have hB₀ : 0 ≤ B := hAB.1
  have hA : A ≤ 4*U := hAB.2.2
  have hB : B ≤ 4*U := hAB.2.1.trans hAB.2.2
  obtain ⟨ha₁,ha₂⟩ := factor_bounds hU ht hA₀ hA
  obtain ⟨hb₁,hb₂⟩ := factor_bounds hU ht hB₀ hB
  have h0 : 0 ≤ phaseSlope A B t :=
    add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by linarith) (by positivity))
  have hN : phaseSlope A B t ≤ 8*U/t^2 := by
    have hA' : A/t^2 ≤ 4*U/t^2 := div_le_div_of_nonneg_right hA (sq_nonneg t)
    have hB' : B/t^2 ≤ 4*U/t^2 := div_le_div_of_nonneg_right hB (sq_nonneg t)
    unfold phaseSlope
    have ha := mul_le_mul_of_nonneg_left hb₂ (show 0 ≤ A/t^2 by positivity)
    have hb := mul_le_mul_of_nonneg_right ha₂ (show 0 ≤ B/t^2 by positivity)
    calc
      _ ≤ A/t^2+B/t^2 := add_le_add (by simpa only [mul_one] using ha)
        (by simpa only [one_mul] using hb)
      _ ≤ 4*U/t^2+4*U/t^2 := add_le_add hA' hB'
      _ = _ := by ring
  have hp : (1/4:ℝ) ≤ phaseSquare A B t := by
    calc
      _ = (1/2:ℝ)*(1/2) := by norm_num
      _ ≤ _ := mul_le_mul ha₁ hb₁ (by norm_num) (by linarith)
  have hq : (1/2:ℝ) ≤ Real.sqrt (phaseSquare A B t) :=
    (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have hD : (1/4:ℝ) ≤ 2*phaseSquare A B t*Real.sqrt (phaseSquare A B t) := by
    calc
      _ = 2*(1/4:ℝ)*(1/2) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) hq (by norm_num) (by positivity)
  have hd : 0 < 2*phaseSquare A B t*Real.sqrt (phaseSquare A B t) := by linarith
  unfold ratioSlope
  change |-(phaseSlope A B t)/(2*phaseSquare A B t*Real.sqrt (phaseSquare A B t))| ≤ _
  rw [abs_div,abs_neg,abs_of_nonneg h0,abs_of_pos hd]
  calc
    _ ≤ (8*U/t^2)/(1/4) :=
      (div_le_div_of_nonneg_right hN hd.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hD)
    _ = _ := by ring

private theorem ratio_slice_measurable (U t : ℝ) : Measurable (tailRatio U t) := by
  change Measurable (fun ξ => (Real.sqrt (phaseSquare (edgePlus U ξ) (edgeMinus U ξ) t))⁻¹)
  unfold phaseSquare edgePlus edgeMinus boundedMass
  fun_prop

private theorem ratio_norm_bound {U y : ℝ} (hU : 0 < U) (hy : 8*U < y) (ξ : ResolvedPair) :
    ‖tailRatio U y ξ‖ ≤ 2 := by
  have hAB := edge_bounds hU.le ξ
  have hl := factor_bounds hU hy (hAB.1.trans hAB.2.1) hAB.2.2
  have hr := factor_bounds hU hy hAB.1 (hAB.2.1.trans hAB.2.2)
  have hp : (1/4:ℝ) ≤ phaseSquare (edgePlus U ξ) (edgeMinus U ξ) y := by
    calc _ = (1/2:ℝ)*(1/2) := by norm_num
         _ ≤ _ := mul_le_mul hl.1 hr.1 (by norm_num) (by linarith)
  have hq : (1/2:ℝ) ≤ Real.sqrt (phaseSquare (edgePlus U ξ) (edgeMinus U ξ) y) :=
    (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  change ‖(Real.sqrt (phaseSquare (edgePlus U ξ) (edgeMinus U ξ) y))⁻¹‖ ≤ 2
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((1/2:ℝ))⁻¹ := inv_anti₀ (by norm_num) hq
    _ = _ := by norm_num

private theorem ratio_integrable {U y : ℝ} (hU : 0 < U) (hy : 8*U < y)
    (μ : Measure ResolvedPair) [IsFiniteMeasure μ] : Integrable (tailRatio U y) μ :=
  Integrable.of_bound (ratio_slice_measurable U y).aestronglyMeasurable 2
    (ae_of_all _ (ratio_norm_bound hU hy))

/-- Uniform slopes on the actual moving symmetric window, before taking
any spectral limit. The constants do not depend on the sampled masses. -/
theorem highWeight_moving_slope {U s y : ℝ} (hU : 0 < U) (hs : 16*U < s)
    (hy : |y-s| < s/2) (μ : Measure ResolvedPair) [IsFiniteMeasure μ] :
    |highWeight U μ y-highWeight U μ s| ≤ (16*μ.real univ/s)*|y-s| := by
  have hs₀ : 0 < s := by linarith
  have hsH : 8*U < s := by linarith
  have hyS : s/2 < y := by
    have h := (abs_lt.mp hy).1
    linarith
  have hyH : 8*U < y := by linarith
  have hSlope (ξ : ResolvedPair) : |tailRatio U y ξ-tailRatio U s ξ| ≤ (8/s)*|y-s| := by
    have hD (t : ℝ) (ht : t ∈ Ioi (s/2)) :
        HasDerivWithinAt (fun t => tailRatio U t ξ) (ratioSlope U t ξ) (Ioi (s/2)) t :=
      (tailRatio_hasDerivAt hU (by linarith [show s/2<t from ht]) ξ).hasDerivWithinAt
    have hB (t : ℝ) (ht : t ∈ Ioi (s/2)) : ‖ratioSlope U t ξ‖ ≤ 8/s := by
      have h1 : s/2 < t := ht
      have h2 : 8*U < t := by linarith
      have ht₀ : 0 < t := by linarith
      rw [Real.norm_eq_abs]
      calc
        _ ≤ 32*U/t^2 := tailRatio_derivative_bound hU h2 ξ
        _ ≤ 4/t := by
          rw [div_le_div_iff₀ (sq_pos_of_pos ht₀) ht₀]
          nlinarith [mul_nonneg ht₀.le (sub_nonneg.mpr h2.le)]
        _ ≤ 8/s := by
          rw [div_le_div_iff₀ ht₀ hs₀]
          linarith
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB (convex_Ioi _)
        (show s ∈ Ioi (s/2) by change s/2<s; linarith) (show y ∈ Ioi (s/2) from hyS)
  unfold highWeight
  rw [ite_eq_left hyH,ite_eq_left hsH, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    ← integral_sub (ratio_integrable hU hyH μ) (ratio_integrable hU hsH μ)]
  have hI := norm_integral_le_of_norm_le
    (f:=fun ξ => tailRatio U y ξ-tailRatio U s ξ)
    (integrable_const ((8/s)*|y-s|) (μ:=μ))
    (ae_of_all μ (fun ξ => by simpa only [Real.norm_eq_abs] using hSlope ξ))
  rw [integral_const,smul_eq_mul,Real.norm_eq_abs] at hI
  calc
    _ ≤ 2*(μ.real univ*((8/s)*|y-s|)) := mul_le_mul_of_nonneg_left hI (by norm_num)
    _ = _ := by ring

def highDensity (U : ℝ) (μ : Measure ResolvedPair) (y : ℝ) : ℝ := highWeight U μ y/y^2
def highPVWeight (U : ℝ) (μ : Measure ResolvedPair) (y : ℝ) : ℝ := highWeight U μ y/y

private theorem weight_eq_y_density (U : ℝ) (μ : Measure ResolvedPair) (y : ℝ) :
    highPVWeight U μ y = y*highDensity U μ y := by
  unfold highPVWeight highDensity
  by_cases h : y = 0
  · simp [h]
  · field_simp [h]

private theorem weight_measurable (U : ℝ) (μ : Measure ResolvedPair) [SFinite μ] :
    Measurable (highPVWeight U μ) := (highWeight_measurable U μ).div measurable_id

/-- The local slope required by the already verified Plemelj/PV theorem,
with uniform O(s⁻²) rate for the actual moving moment. -/
theorem highPVWeight_moving_slope {U s y : ℝ} (hU : 0 < U) (hs : 16*U < s)
    (hy : |y-s| < s/2) (μ : Measure ResolvedPair) [IsFiniteMeasure μ] :
    |highPVWeight U μ y-highPVWeight U μ s| ≤ (40*μ.real univ/s^2)*|y-s| := by
  have hs₀ : 0 < s := by linarith
  have hyS : s/2 < y := by linarith [(abs_lt.mp hy).1]
  have hy₀ : 0 < y := by linarith
  let D := μ.real univ
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hsy : 1/y ≤ 2/s := by
    rw [div_le_div_iff₀ hy₀ hs₀]
    linarith
  have hsy' : 1/(s*y) ≤ 2/s^2 := by
    rw [div_le_div_iff₀ (mul_pos hs₀ hy₀) (sq_pos_of_pos hs₀)]
    nlinarith [mul_nonneg hs₀.le (sub_nonneg.mpr hyS.le)]
  have hB : |highWeight U μ s| ≤ 4*D := by
    rw [abs_of_nonneg (highWeight_bounds hU μ s).1]
    exact (highWeight_bounds hU μ s).2
  have h := highWeight_moving_slope hU hs hy μ
  unfold highPVWeight
  have he : highWeight U μ y/y-highWeight U μ s/s =
      (highWeight U μ y-highWeight U μ s)/y+
      highWeight U μ s*((s-y)/(s*y)) := by
    field_simp [hs₀.ne',hy₀.ne']
    ring
  rw [he]
  calc
    _ ≤ |(highWeight U μ y-highWeight U μ s)/y|+
      |highWeight U μ s*((s-y)/(s*y))| := abs_add_le _ _
    _ = |highWeight U μ y-highWeight U μ s| * (1/y)+
      |highWeight U μ s| * (1/(s*y))*|y-s| := by
        rw [abs_mul,abs_div,abs_div,abs_of_pos hy₀,abs_of_pos (mul_pos hs₀ hy₀),
          abs_sub_comm s y]
        ring
    _ ≤ ((16*D/s)*|y-s|)*(2/s)+(4*D)*(2/s^2)*|y-s| := by
      exact add_le_add (mul_le_mul h hsy (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul hB hsy' (by positivity) (by positivity)) (abs_nonneg _))
    _ = _ := by ring

section Physical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem physical_ceiling_pos (S : SpectralPort ι) {x a b : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < MixedKernelLog.ceilingMass S (x+a+b) := by
  have hs : 0 ≤ ∑ i, S.mass i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold MixedKernelLog.ceilingMass
  linarith

private theorem high_measure_identity (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    let μ := actualSamples S x a b
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    P.mu.restrict (Ioi (8*U)) =
      volume.withDensity (fun y => ENNReal.ofReal (highDensity U μ y)) := by
  intro U μ P
  have hu : 0 < U := physical_ceiling_pos S hx ha hb
  rw [actual_high_density_restrict S x a b δ hx ha hb hd hg]
  exact congrArg (volume.withDensity)
    (funext (highWeight_eq_density hu μ))

private theorem highDensity_integrable (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    Integrable (highDensity (MixedKernelLog.ceilingMass S (x+a+b)) (actualSamples S x a b)) := by
  let U := MixedKernelLog.ceilingMass S (x+a+b)
  let μ := actualSamples S x a b
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  have hu : 0 < U := physical_ceiling_pos S hx ha hb
  have hm : Measurable (highDensity U μ) :=
    (highWeight_measurable U μ).div (show Measurable (fun y : ℝ => y^2) by fun_prop)
  have hfin := P.finite
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ fun y => div_nonneg (highWeight_bounds hu μ y).1 (sq_nonneg y))).1
  have hr := high_measure_identity S x a b δ hx ha hb hd hg
  change P.mu.restrict (Ioi (8*U)) =
    volume.withDensity (fun y => ENNReal.ofReal (highDensity U μ y)) at hr
  rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← hr]
  exact (measure_lt_top (P.mu.restrict (Ioi (8*U))) univ).ne

private theorem relative_weight_integrable (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    let μ := actualSamples S x a b
    Integrable (fun y : ℝ => highPVWeight U μ y/(1+|y|)) := by
  intro U μ
  simp_rw [weight_eq_y_density]
  exact Boundary.clamped_weighted_integrable _ (highDensity_integrable S x a b δ hx ha hb hd hg)

private theorem lowerDenominator_add (s ε y : ℝ) :
    (y:ℂ)+Boundary.denominator s ε 0 = Boundary.denominator s ε y := by
  unfold Boundary.denominator
  push_cast
  ring

private theorem lowerDenominator_nonzero {s ε y : ℝ} (he : 0 < ε) :
    Boundary.denominator s ε y ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [Boundary.denominator,Complex.mul_im,he.ne'] at hi

private theorem realInput_integrable (P : PositiveShearMeasure) (s ε : ℝ) (he : 0 < ε) :
    let ζ := Boundary.denominator s ε 0
    Integrable (fun y : ℝ => ζ*((y:ℂ)/((y:ℂ)+ζ))) P.mu := by
  intro ζ
  have hfin := P.finite
  have hi : Integrable (fun y : ℝ => (Boundary.denominator s ε y)⁻¹) P.mu := by
    apply Integrable.of_bound (by
      exact (show Measurable (fun y : ℝ => (Boundary.denominator s ε y)⁻¹) by
        unfold Boundary.denominator; fun_prop).aestronglyMeasurable) ε⁻¹
    apply ae_of_all
    intro y
    rw [norm_inv]
    apply inv_anti₀ he
    have h := Complex.abs_im_le_norm (Boundary.denominator s ε y)
    simpa [Boundary.denominator,Complex.mul_im,abs_of_pos he] using h
  apply ((integrable_const ζ).sub (hi.const_mul (ζ^2))).congr
  apply ae_of_all
  intro y
  have hEq : (y:ℂ)+ζ = Boundary.denominator s ε y := lowerDenominator_add s ε y
  have hn : (y:ℂ)+ζ ≠ 0 := by rw [hEq]; exact lowerDenominator_nonzero he
  change ζ-ζ^2*(Boundary.denominator s ε y)⁻¹ = ζ*((y:ℂ)/((y:ℂ)+ζ))
  rw [← hEq]
  field_simp [hn]
  ring

private theorem lower_piece_limit (P : PositiveShearMeasure) {T s : ℝ}
    (hT : 0 ≤ T) (hs : T < s) :
    Tendsto (fun ε : ℝ => ∫ y in Iic T,
      Boundary.denominator s ε 0*((y:ℂ)/Boundary.denominator s ε y) ∂P.mu)
      (𝓝[>] (0:ℝ)) (𝓝 ((-(s:ℂ))*((∫ y in Iic T, y/(y-s) ∂P.mu : ℝ):ℂ))) := by
  let μ := P.mu.restrict (Iic T)
  have hfin := P.finite
  have hs₀ : 0 < s := hT.trans_lt hs
  have hy : ∀ᵐ y ∂μ, 0 ≤ y ∧ y ≤ T := by
    filter_upwards [ae_mono (Measure.restrict_le_self) P.gap,
      ae_restrict_mem (μ:=P.mu) (measurableSet_Iic : MeasurableSet (Iic T))] with y h₁ h₂
    exact ⟨P.gap_pos.le.trans h₁,h₂⟩
  have hlim : Tendsto (fun ε : ℝ => ∫ y : ℝ,
      Boundary.denominator s ε 0*((y:ℂ)/Boundary.denominator s ε y) ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y : ℝ, (-(s:ℂ))*(((y/(y-s):ℝ):ℂ)) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _ => (s+1)*T/(s-T))
    · exact Eventually.of_forall (fun ε => (show Measurable (fun y : ℝ =>
        Boundary.denominator s ε 0*((y:ℂ)/Boundary.denominator s ε y)) by
          unfold Boundary.denominator; fun_prop).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
        nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with ε he he₁
      have he₀ : 0 < ε := he
      filter_upwards [hy] with y hy'
      have hν : ‖Boundary.denominator s ε 0‖ ≤ s+ε := by
        have h := norm_sub_le (-(s:ℂ)) ((ε:ℂ)*Complex.I)
        simpa [Boundary.denominator,norm_mul,Complex.norm_real,abs_of_nonneg hs₀.le,
          abs_of_nonneg he₀.le] using h
      have hδ : s-T ≤ ‖Boundary.denominator s ε y‖ := by
        have h := Complex.abs_re_le_norm (Boundary.denominator s ε y)
        have hp : (Boundary.denominator s ε y).re = y-s := by
          simp [Boundary.denominator,Complex.mul_re]
        rw [hp, abs_of_nonpos (by linarith [hy'.2])] at h
        linarith [hy'.2]
      rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy'.1,← mul_div_assoc]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul (hν.trans (by linarith [show ε≤1 from he₁.le])) hy'.2 hy'.1
          (by positivity)) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hs) hδ)
    · exact integrable_const _
    · filter_upwards [hy] with y hy'
      have hn : y-s ≠ 0 := (sub_neg.mpr (hy'.2.trans_lt hs)).ne
      have hN : Boundary.denominator s 0 y ≠ 0 := by
        intro hz
        have hRe := congrArg Complex.re hz
        exact hn (by simpa [Boundary.denominator,Complex.mul_re] using hRe)
      have hC : ContinuousAt (fun ε : ℝ =>
          Boundary.denominator s ε 0*((y:ℂ)/Boundary.denominator s ε y)) 0 := by
        have h₁ : ContinuousAt (fun ε : ℝ => Boundary.denominator s ε 0) 0 := by
          unfold Boundary.denominator; fun_prop
        have h₂ : ContinuousAt (fun ε : ℝ => Boundary.denominator s ε y) 0 := by
          unfold Boundary.denominator; fun_prop
        exact h₁.mul (continuousAt_const.div h₂ hN)
      simpa [Boundary.denominator,Complex.ofReal_div,Complex.ofReal_sub] using
        hC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rw [integral_const_mul,integral_complex_ofReal] at hlim
  exact hlim

private theorem high_piece_eq (S : SpectralPort ι) (x a b δ s ε : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let μ := actualSamples S x a b
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    let ζ := Boundary.denominator s ε 0
    (∫ y in Ioi (8*U), ζ*((y:ℂ)/Boundary.denominator s ε y) ∂P.mu) =
      ζ*Boundary.stieltjes (highPVWeight U μ) s ε := by
  intro P μ U ζ
  have hU : 0 < U := physical_ceiling_pos S hx ha hb
  have hm : Measurable (fun y : ℝ => ENNReal.ofReal (highDensity U μ y)) :=
    ENNReal.measurable_ofReal.comp ((highWeight_measurable U μ).div
      (show Measurable (fun y : ℝ => y^2) by fun_prop))
  rw [high_measure_identity S x a b δ hx ha hb hd hg,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  unfold Boundary.stieltjes
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change (ENNReal.ofReal (highDensity U μ y)).toReal •
    (ζ*((y:ℂ)/Boundary.denominator s ε y)) =
      ζ*((highPVWeight U μ y:ℂ)/Boundary.denominator s ε y)
  have hy : 0 ≤ highDensity U μ y := div_nonneg (highWeight_bounds hU μ y).1 (sq_nonneg y)
  rw [ENNReal.toReal_ofReal hy,Complex.real_smul,weight_eq_y_density,Complex.ofReal_mul]
  ring

/-- Literal full boundary on the verified high interval: the high part is
the checked symmetric principal value, and the separated lower measure is
kept as an ordinary integral. No density for the inverse is used. -/
def fullLip (Q : PositiveShearMeasure) (μ : Measure ResolvedPair) (U M s : ℝ) : ℂ :=
  ((M/(32*Real.pi^2):ℝ):ℂ)*(-(s:ℂ))*
    (((∫ y in Iic (8*U), y/(y-s) ∂Q.mu : ℝ):ℂ)+
      (PrincipalValue.principalValue (highPVWeight U μ) s (s/2):ℂ)+
      (↑(Real.pi*highPVWeight U μ s):ℂ)*Complex.I)

theorem physical_full_high_lowerLip (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hs : 16*MixedKernelLog.ceilingMass S (x+a+b) < s) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let μ := actualSamples S x a b
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    Tendsto (fun ε : ℝ => clampedComplex P M (Boundary.denominator s ε 0))
      (𝓝[>] (0:ℝ)) (𝓝 (fullLip P μ U M s)) := by
  intro P μ U
  have hU : 0 < U := physical_ceiling_pos S hx ha hb
  have hs₀ : 0 < s := by linarith
  have hT : 0 ≤ 8*U := by positivity
  have hTs : 8*U < s := by linarith
  have hLow := lower_piece_limit P hT hTs
  have hHigh := PrincipalValue.stieltjes_full_boundary (highPVWeight U μ) s (s/2)
    (40*μ.real univ/s^2) (by positivity) (by positivity)
    (weight_measurable U μ)
    (fun y hy => highPVWeight_moving_slope hU hs hy μ)
    (relative_weight_integrable S x a b δ hx ha hb hd hg)
  have hZ : Tendsto (fun ε => Boundary.denominator s ε 0) (𝓝[>] (0:ℝ)) (𝓝 (-(s:ℂ))) := by
    have h : ContinuousAt (fun ε : ℝ => Boundary.denominator s ε 0) 0 := by
      unfold Boundary.denominator; fun_prop
    simpa [Boundary.denominator] using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have h := (hLow.add (hZ.mul hHigh)).const_mul (((M/(32*Real.pi^2):ℝ):ℂ))
  have hL : (((M/(32*Real.pi^2):ℝ):ℂ))*
       ((-(s:ℂ))*((∫ y in Iic (8*U), y/(y-s) ∂P.mu : ℝ):ℂ)+
         (-(s:ℂ))*((PrincipalValue.principalValue (highPVWeight U μ) s (s/2):ℂ)+
            (↑(Real.pi*highPVWeight U μ s):ℂ)*Complex.I)) = fullLip P μ U M s := by
    unfold fullLip
    ring
  rw [hL] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε he
  have he₀ : 0 < ε := he
  let ζ := Boundary.denominator s ε 0
  have hI := realInput_integrable P s ε he₀
  have hJ (y : ℝ) : (y:ℂ)+ζ = Boundary.denominator s ε y := lowerDenominator_add s ε y
  unfold clampedComplex
  change (((M/(32*Real.pi^2):ℝ):ℂ))*
    ((∫ y in Iic (8*U), ζ*((y:ℂ)/Boundary.denominator s ε y) ∂P.mu)+
      ζ*Boundary.stieltjes (highPVWeight U μ) s ε) =
    (((M/(32*Real.pi^2):ℝ):ℂ))*∫ y, ζ*((y:ℂ)/((y:ℂ)+ζ)) ∂P.mu
  rw [← high_piece_eq S x a b δ s ε hx ha hb hd hg]
  simp_rw [← hJ]
  simp only [Complex.ofReal_zero,zero_add]
  congr 1
  have hInt := integral_add_compl (s:=Iic (8*U)) measurableSet_Iic hI
  simpa only [compl_Iic] using hInt

#print axioms tailRatio_hasDerivAt
#print axioms tailRatio_derivative_bound
#print axioms highWeight_moving_slope
#print axioms highPVWeight_moving_slope
#print axioms physical_full_high_lowerLip

section Comparison

private theorem invSq_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => (y^2)⁻¹) (Ioi a) := by
  apply (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) ha).congr_fun _ measurableSet_Ioi
  intro y hy
  change y ^ (-2:ℝ) = (y^2)⁻¹
  rw [show (-2:ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg (ha.le.trans hy.le),Real.rpow_ofNat]

private theorem invSq_integral {a : ℝ} (ha : 0 < a) :
    ∫ y : ℝ in Ioi a, (y^2)⁻¹ = a⁻¹ := by
  calc
    _ = ∫ y : ℝ in Ioi a, y ^ (-2:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change (y^2)⁻¹ = y ^ (-2:ℝ)
      rw [show (-2:ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg (ha.le.trans hy.le),Real.rpow_ofNat]
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
      norm_num [Real.rpow_neg_one]

private def comparisonIntegrand (U : ℝ) (μ : Measure ResolvedPair) (s y : ℝ) : ℝ :=
  s*(PrincipalValue.remainder (highPVWeight U μ) s (s/2) y+highPVWeight U μ y/(y+s))

private theorem comparison_inside {U s y : ℝ} (hU : 0 < U) (hs : 16*U < s)
    (hy : |y-s| < s/2) (μ : Measure ResolvedPair) [IsFiniteMeasure μ] :
    |comparisonIntegrand U μ s y| ≤ 64*μ.real univ/s := by
  let D := μ.real univ
  let f := highPVWeight U μ
  have hd : 0 ≤ D := ENNReal.toReal_nonneg
  have hs₀ : 0 < s := by linarith
  have hyS : s/2 < y := by linarith [(abs_lt.mp hy).1]
  have hy₀ : 0 < y := by linarith
  have hY : 0 < y+s := by linarith
  have hR : |(f y-f s)/(y-s)| ≤ 40*D/s^2 := by
    rw [abs_div]
    by_cases h : y-s = 0
    · simp [h]
      positivity
    · exact (div_le_iff₀ (abs_pos.mpr h)).2 (highPVWeight_moving_slope hU hs hy μ)
  have hF : |f y| ≤ 8*D/s := by
    unfold f highPVWeight
    have hW := highWeight_bounds hU μ y
    rw [abs_div,abs_of_nonneg hW.1,abs_of_pos hy₀]
    calc
      _ ≤ 4*D/y := div_le_div_of_nonneg_right hW.2 hy₀.le
      _ = (4*D)*(1/y) := by ring
      _ ≤ (4*D)*(2/s) := mul_le_mul_of_nonneg_left
        ((div_le_div_iff₀ hy₀ hs₀).2 (by linarith)) (by positivity)
      _ = _ := by ring
  have hAux : s*(|f y|/(y+s)) ≤ 8*D/s := by
    calc
      _ = (s/(y+s))*|f y| := by ring
      _ ≤ 1*(8*D/s) := mul_le_mul ((div_le_one₀ hY).2 (by linarith)) hF (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hW : y ∈ PrincipalValue.window s (s/2) := hy
  unfold comparisonIntegrand PrincipalValue.remainder PrincipalValue.constantCore
  rw [indicator_of_mem hW,abs_mul,abs_of_pos hs₀]
  calc
    _ ≤ s*(|(f y-f s)/(y-s)|+|f y/(y+s)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hs₀.le
    _ = s*|(f y-f s)/(y-s)|+s*(|f y|/(y+s)) := by
      rw [abs_div (f y),abs_of_pos hY]
      ring
    _ ≤ s*(40*D/s^2)+8*D/s := add_le_add (mul_le_mul_of_nonneg_left hR hs₀.le) hAux
    _ ≤ _ := by
      change _ ≤ 64*D/s
      have h : s*(40*D/s^2) = 40*D/s := by field_simp [hs₀.ne']
      rw [h,← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hs₀.le

private theorem comparison_outside_identity {U s y : ℝ}
    (hn : ¬ |y-s| < s/2) (hy : y ≠ 0) (hd : y-s ≠ 0) (hp : y+s ≠ 0)
    (μ : Measure ResolvedPair) :
    comparisonIntegrand U μ s y = 2*s*highWeight U μ y/((y-s)*(y+s)) := by
  unfold comparisonIntegrand PrincipalValue.remainder PrincipalValue.constantCore highPVWeight
  rw [indicator_of_notMem (show y ∉ PrincipalValue.window s (s/2) from hn),sub_zero]
  field_simp [hy,hd,hp]
  ring

private theorem comparison_pointwise {U s : ℝ} (hU : 0 < U) (hs : 16*U < s)
    (μ : Measure ResolvedPair) [IsFiniteMeasure μ] (y : ℝ) :
    |comparisonIntegrand U μ s y| ≤
      (Icc 0 (2*s)).indicator (fun _ : ℝ => 64*μ.real univ/s) y+
        (Ioi (2*s)).indicator (fun y : ℝ => 16*μ.real univ*s*(y^2)⁻¹) y := by
  let D := μ.real univ
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hs₀ : 0 < s := by linarith
  by_cases hneg : y < 0
  · have hT : ¬ 8*U < y := by linarith
    have hwin : y ∉ PrincipalValue.window s (s/2) := by
      intro h
      have h' := (abs_lt.mp (show |y-s| < s/2 from h)).1
      linarith
    unfold comparisonIntegrand PrincipalValue.remainder PrincipalValue.constantCore highPVWeight
    rw [indicator_of_notMem hwin]
    simp [highWeight,hT,not_le.mpr hneg,show ¬ 2*s < y by linarith]
  have hy₀ : 0 ≤ y := le_of_not_gt hneg
  by_cases hlarge : 2*s < y
  · have hy : 0 < y := by linarith
    have hd : 0 < y-s := by linarith
    have hp : 0 < y+s := by linarith
    have hnowin : ¬ |y-s| < s/2 := by rw [abs_of_pos hd]; linarith
    have hDenum : y^2/2 ≤ (y-s)*(y+s) := by
      calc
        _ = (y/2)*y := by ring
        _ ≤ _ := mul_le_mul (by linarith) (by linarith) hy.le hd.le
    have hW := highWeight_bounds hU μ y
    rw [indicator_of_notMem (show y ∉ Icc (0:ℝ) (2*s) from fun h => (not_le_of_gt hlarge) h.2),
      indicator_of_mem (show y∈Ioi (2*s) from hlarge), zero_add,
      comparison_outside_identity hnowin hy.ne' hd.ne' hp.ne',
      abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) hW.1) (mul_nonneg hd.le hp.le))]
    calc
      _ ≤ (2*s*(4*D))/((y-s)*(y+s)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW.2 (by positivity)) (by positivity)
      _ ≤ (2*s*(4*D))/(y^2/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hDenum
      _ = _ := by ring
  have hy₂ : y ≤ 2*s := le_of_not_gt hlarge
  rw [indicator_of_mem (show y ∈ Icc (0:ℝ) (2*s) from ⟨hy₀,hy₂⟩),
      indicator_of_notMem (show y ∉ Ioi (2*s) from hlarge),add_zero]
  by_cases hw : |y-s| < s/2
  · exact comparison_inside hU hs hw μ
  by_cases hy : y = 0
  · subst y
    have hwin : (0:ℝ) ∉ PrincipalValue.window s (s/2) := hw
    unfold comparisonIntegrand PrincipalValue.remainder PrincipalValue.constantCore highPVWeight
    rw [indicator_of_notMem hwin]
    simp
    positivity
  · have hp : 0 < y+s := by linarith
    have hdist : s/2 ≤ |y-s| := le_of_not_gt hw
    have hd : y-s ≠ 0 := (show 0 < |y-s| from (by linarith : (0:ℝ)<s/2).trans_le hdist).ne'
      |> abs_ne_zero.mp
    have hden : s^2/2 ≤ |y-s| * (y+s) := by
      calc
        _ = (s/2)*s := by ring
        _ ≤ _ := mul_le_mul hdist (by linarith) hs₀.le (abs_nonneg _)
    have hW := highWeight_bounds hU μ y
    rw [comparison_outside_identity hw hy hd hp.ne',abs_div,
      abs_of_nonneg (mul_nonneg (by positivity) hW.1),abs_mul,abs_of_pos hp]
    calc
      _ ≤ (2*s*(4*D))/(|y-s| * (y+s)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW.2 (by positivity)) (by positivity)
      _ ≤ (2*s*(4*D))/(s^2/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ _ := by
        have h : (2*s*(4*D))/(s^2/2) = 16*D/s := by field_simp [hs₀.ne']; ring
        rw [h]
        exact div_le_div_of_nonneg_right (by linarith) hs₀.le

/-- Compare the real symmetric PV to the spacelike Stieltjes term.
The error is bounded without postulating the asymptotic of a transform. -/
theorem highPV_spacelike_difference_bounded {U s : ℝ} (hU : 0 < U) (hs : 16*U < s) (hs₁ : 1 ≤ s)
    (μ : Measure ResolvedPair) [IsFiniteMeasure μ]
    (hweight : Integrable (fun y : ℝ => highPVWeight U μ y/(1+|y|))) :
    |s*(PrincipalValue.principalValue (highPVWeight U μ) s (s/2)+
      ∫ y : ℝ, highPVWeight U μ y/(y+s))| ≤ 136*μ.real univ := by
  let D := μ.real univ
  let f := highPVWeight U μ
  have hs₀ : 0 < s := by linarith
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hf : Integrable (fun y : ℝ => f y/(y+s)) := by
    apply hweight.norm.mono'
      ((weight_measurable U μ).div (by fun_prop)).aestronglyMeasurable
    apply ae_of_all
    intro y
    change ‖f y/(y+s)‖ ≤ ‖f y/(1+|y|)‖
    by_cases hy : 8*U < y
    · have hy₀ : 0 ≤ y := by linarith
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (by linarith : 0 < y+s),
        Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 1+|y|),abs_of_nonneg hy₀]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
    · have h0 : f y = 0 := by simp [f,highPVWeight,highWeight,hy]
      simp [h0]
  have hrem : Integrable (PrincipalValue.remainder f s (s/2)) :=
    PrincipalValue.remainder_integrable f s (s/2) (40*D/s^2) (by positivity) (by positivity)
      (weight_measurable U μ) (fun y hy => highPVWeight_moving_slope hU hs hy μ) hweight
  let B₁ := (Icc 0 (2*s)).indicator (fun _ : ℝ => 64*D/s)
  let B₂ := (Ioi (2*s)).indicator (fun y : ℝ => 16*D*s*(y^2)⁻¹)
  have hi₁ : Integrable B₁ := integrable_indicator_iff measurableSet_Icc |>.2
    (integrableOn_const (by exact isCompact_Icc.measure_lt_top.ne))
  have hi₂ : Integrable B₂ := integrable_indicator_iff measurableSet_Ioi |>.2
    ((invSq_integrable (by positivity : 0 < 2*s)).const_mul (16*D*s))
  have hb₁ : (∫ y : ℝ, B₁ y) = 128*D := by
    unfold B₁
    rw [integral_indicator measurableSet_Icc,integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,
      sub_zero,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*s),smul_eq_mul]
    field_simp [hs₀.ne']
    ring
  have hb₂ : (∫ y : ℝ, B₂ y) = 8*D := by
    unfold B₂
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,invSq_integral (by positivity : 0 < 2*s)]
    field_simp [hs₀.ne']
    ring
  have hh := norm_integral_le_of_norm_le (f:=comparisonIntegrand U μ s) (hi₁.add hi₂)
    (ae_of_all volume (fun y => by
      simpa only [Real.norm_eq_abs,Pi.add_apply] using comparison_pointwise hU hs μ y))
  change ‖∫ y : ℝ, comparisonIntegrand U μ s y‖ ≤ ∫ y : ℝ, B₁ y+B₂ y at hh
  rw [integral_add hi₁ hi₂,hb₁,hb₂] at hh
  unfold comparisonIntegrand at hh
  rw [integral_const_mul,integral_add hrem hf,Real.norm_eq_abs] at hh
  unfold PrincipalValue.principalValue
  linarith

private theorem low_integral_bounded (Q : PositiveShearMeasure) {T s : ℝ}
    (hT : 0 ≤ T) (hs : 2*T < s) :
    |s*((∫ y in Iic T, y/(y-s) ∂Q.mu)+(∫ y in Iic T, y/(y+s) ∂Q.mu))| ≤
      3*T*Q.mu.real univ := by
  have hfin := Q.finite
  let μ := Q.mu.restrict (Iic T)
  have hs₀ : 0 < s := by linarith
  have hy : ∀ᵐ y ∂μ, 0 ≤ y ∧ y ≤ T := by
    filter_upwards [ae_mono Measure.restrict_le_self Q.gap,
      ae_restrict_mem (μ:=Q.mu) (measurableSet_Iic : MeasurableSet (Iic T))] with y hg ht
    exact ⟨Q.gap_pos.le.trans hg,ht⟩
  have hminus : ‖∫ y : ℝ, s*(y/(y-s)) ∂μ‖ ≤ 2*T*μ.real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hy] with y h
    have hd : 0 < s-y := by linarith [h.2]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hs₀,abs_div,abs_of_nonneg h.1,
      abs_of_nonpos (by linarith : y-s ≤ 0),neg_sub,← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hs₀.le (sub_nonneg.mpr h.2),
      mul_nonneg hT (show 0 ≤ s-2*y by linarith [h.2])]
  have hplus : ‖∫ y : ℝ, s*(y/(y+s)) ∂μ‖ ≤ T*μ.real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hy] with y h
    have hd : 0 < y+s := by linarith [h.1]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hs₀.le (div_nonneg h.1 hd.le)),
      ← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hs₀.le (sub_nonneg.mpr h.2),mul_nonneg hT h.1]
  rw [integral_const_mul,Real.norm_eq_abs] at hminus hplus
  have hμ : μ.real univ ≤ Q.mu.real univ :=
    ENNReal.toReal_mono (measure_lt_top _ _).ne (Measure.restrict_apply_le _ _)
  change |s*((∫ y : ℝ, y/(y-s) ∂μ)+(∫ y : ℝ, y/(y+s) ∂μ))| ≤ _
  rw [mul_add]
  calc
    _ ≤ |s*(∫ y : ℝ, y/(y-s) ∂μ)|+|s*(∫ y : ℝ, y/(y+s) ∂μ)| := abs_add_le _ _
    _ ≤ 2*T*μ.real univ+T*μ.real univ := add_le_add hminus hplus
    _ ≤ _ := by nlinarith [mul_nonneg hT (sub_nonneg.mpr hμ)]

private theorem spacelike_high_piece (S : SpectralPort ι) (x a b δ s : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let μ := actualSamples S x a b
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    (∫ y in Ioi (8*U), y/(y+s) ∂P.mu) = ∫ y : ℝ, highPVWeight U μ y/(y+s) := by
  intro P μ U
  have hU := physical_ceiling_pos S hx ha hb
  have hm : Measurable (fun y : ℝ => ENNReal.ofReal (highDensity U μ y)) :=
    ENNReal.measurable_ofReal.comp ((highWeight_measurable U μ).div
      (show Measurable (fun y : ℝ => y^2) by fun_prop))
  rw [high_measure_identity S x a b δ hx ha hb hd hg,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change (ENNReal.ofReal (highDensity U μ y)).toReal • (y/(y+s)) = highPVWeight U μ y/(y+s)
  have hnon : 0 ≤ highDensity U μ y := div_nonneg (highWeight_bounds hU μ y).1 (sq_nonneg y)
  rw [ENNReal.toReal_ofReal hnon,smul_eq_mul,weight_eq_y_density]
  ring

theorem physical_real_lip_minus_euclidean_bounded (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hM : 0 ≤ M) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hs : 16*MixedKernelLog.ceilingMass S (x+a+b) < s) (hs₁ : 1 ≤ s) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let μ := actualSamples S x a b
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    |(fullLip Q μ U M s).re-pairKernelZ S.dynamics M x a b s| ≤
      (M/(32*Real.pi^2))*(136*μ.real univ + 3*(8*U)*Q.mu.real univ) := by
  intro Q μ U
  let C := M/(32*Real.pi^2)
  have hC : 0 ≤ C := by unfold C; positivity
  have hU : 0 < U := physical_ceiling_pos S hx ha hb
  have hT : 0 ≤ 8*U := by positivity
  have hs₀ : 0 < s := by linarith
  have hsT : 2*(8*U) < s := by linarith
  have hhigh := highPV_spacelike_difference_bounded hU hs hs₁ μ
    (relative_weight_integrable S x a b δ hx ha hb hd hg)
  have hlow := low_integral_bounded Q hT hsT
  have hresponse := integral_add_compl (s:=Ioi (8*U)) measurableSet_Ioi
    (positive_shear_response_integrable Q s hs₀.le)
  rw [compl_Ioi,spacelike_high_piece S x a b δ s hx ha hb hd hg] at hresponse
  have hR : Q.response s = (∫ y : ℝ, highPVWeight U μ y/(y+s))+
      (∫ y in Iic (8*U), y/(y+s) ∂Q.mu) := hresponse.symm
  rw [pairKernel_single_shear_measure S M x a b δ s hx hd hg hs₀.le]
  change |(fullLip Q μ U M s).re-s*C*Q.response s| ≤ _
  rw [hR]
  unfold fullLip
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,
    Complex.neg_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    sub_zero,add_zero,zero_add,neg_zero]
  have heq :
      C * -s * ((∫ y in Iic (8*U), y/(y-s) ∂Q.mu) +
          PrincipalValue.principalValue (highPVWeight U μ) s (s/2)) -
        s * C * ((∫ y : ℝ, highPVWeight U μ y/(y+s))+
          (∫ y in Iic (8*U), y/(y+s) ∂Q.mu)) =
      -C*(s*(PrincipalValue.principalValue (highPVWeight U μ) s (s/2)+
          (∫ y : ℝ, highPVWeight U μ y/(y+s)))+
        s*((∫ y in Iic (8*U), y/(y-s) ∂Q.mu)+(∫ y in Iic (8*U), y/(y+s) ∂Q.mu))) := by ring
  change |C * -s * _ - s * C * _| ≤ _
  rw [heq,abs_mul,abs_neg,abs_of_nonneg hC]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) hC).trans
    (mul_le_mul_of_nonneg_left (add_le_add hhigh hlow) hC)

/-- Real lower-lip inverse kernel has the same logarithmic coefficient as
the measured spacelike kernel. The reference squared-mass scale is free. -/
theorem physical_real_lip_log_coefficient (S : SpectralPort ι) (M x a b δ m : ℝ)
    (hM : 0 ≤ M) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hm : 0 < m) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let μ := actualSamples S x a b
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    Tendsto (fun s => (fullLip Q μ U M s).re/Real.log (s/m)) atTop
      (𝓝 (M*a*b/(16*Real.pi^2))) := by
  intro Q μ U
  let D := fun s => (fullLip Q μ U M s).re-pairKernelZ S.dynamics M x a b s
  let C := (M/(32*Real.pi^2))*(136*μ.real univ+3*(8*U)*Q.mu.real univ)
  have hlog : Tendsto (fun s => Real.log (s/m)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hm)
  have hzero : Tendsto (fun s => D s/Real.log (s/m)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x:=C)).div_atTop hlog)
    filter_upwards [eventually_gt_atTop (max (16*U) (max 1 m))] with s hs
    have hsU : 16*U < s := (le_max_left _ _).trans_lt hs
    have hss : max (1:ℝ) m < s := (le_max_right _ _).trans_lt hs
    have hs₁ : 1 ≤ s := (le_max_left _ _).trans hss.le
    have hp : 0 < Real.log (s/m) := Real.log_pos ((one_lt_div hm).2 ((le_max_right _ _).trans_lt hss))
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right
      (physical_real_lip_minus_euclidean_bounded S M x a b δ s hM hx ha hb hd hg hsU hs₁) hp.le
  have h := (MixedKernelLog.physical_pair_log_coefficient_scaled S M x a b δ m
    hM hx ha hb hd hg hm).add hzero
  simp only [add_zero] at h
  exact h.congr (fun s => by unfold D; ring)

#print axioms highPV_spacelike_difference_bounded
#print axioms physical_real_lip_minus_euclidean_bounded
#print axioms physical_real_lip_log_coefficient

end Comparison

section InverseBoundary

private theorem ratio_lower {U s : ℝ} (hU : 0 < U) (hs : 8*U < s) (ξ : ResolvedPair) :
    1 ≤ tailRatio U s ξ := by
  have h := edge_bounds hU.le ξ
  have ha := factor_bounds hU hs (h.1.trans h.2.1) h.2.2
  have hb := factor_bounds hU hs h.1 (h.2.1.trans h.2.2)
  have hp : 0 < phaseSquare (edgePlus U ξ) (edgeMinus U ξ) s :=
    mul_pos (by linarith [ha.1]) (by linarith [hb.1])
  have hq : phaseSquare (edgePlus U ξ) (edgeMinus U ξ) s ≤ 1 := by
    unfold phaseSquare
    exact (mul_le_mul ha.2 hb.2 (by linarith [hb.1]) zero_le_one).trans_eq (mul_one _)
  have hS : Real.sqrt (phaseSquare (edgePlus U ξ) (edgeMinus U ξ) s) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hq
  change 1 ≤ (Real.sqrt (phaseSquare (edgePlus U ξ) (edgeMinus U ξ) s))⁻¹
  rw [← inv_one]
  exact inv_anti₀ (Real.sqrt_pos.2 hp) hS

theorem highWeight_area_lower {U s : ℝ} (hU : 0 < U) (hs : 8*U < s)
    (μ : Measure ResolvedPair) [IsFiniteMeasure μ] :
    2*μ.real univ ≤ highWeight U μ s := by
  have h := integral_mono (integrable_const (1:ℝ)) (ratio_integrable hU hs μ)
    (fun ξ => ratio_lower hU hs ξ)
  rw [integral_const,smul_eq_mul,mul_one] at h
  unfold highWeight
  rw [ite_eq_left hs]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem fullLip_imaginary_exact (Q : PositiveShearMeasure) (μ : Measure ResolvedPair)
    (U M s : ℝ) (hs : s ≠ 0) :
    (fullLip Q μ U M s).im = -(Real.pi*(M/(32*Real.pi^2))*highWeight U μ s) := by
  unfold fullLip highPVWeight
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,
    Complex.neg_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    sub_zero,add_zero,zero_add,neg_zero]
  field_simp [hs,Real.pi_ne_zero]

/-- The actual reciprocal boundary at high energy, where the forward
absorptive denominator is strictly separated from zero. This is a
pointwise inverse limit, not yet an RN density theorem for the released N. -/
theorem physical_inverse_high_lowerLip (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hs : 16*MixedKernelLog.ceilingMass S (x+a+b) < s) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let μ := actualSamples S x a b
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    let Z := fullLip Q μ U M s
    Z ≠ 0 ∧
      Tendsto (fun ε : ℝ => (clampedComplex Q M (Boundary.denominator s ε 0))⁻¹)
        (𝓝[>] (0:ℝ)) (𝓝 Z⁻¹) ∧
      (Z⁻¹).im = highClampedAbsorption S M x a b s/(2*Complex.normSq Z) := by
  intro Q μ U Z
  have hU : 0 < U := physical_ceiling_pos S hx ha.le hb.le
  have hs₀ : 0 < s := by linarith
  have hG := highWeight_area_lower hU (show 8*U<s by linarith) μ
  have hArea : μ.real univ = a*b := actualSamples_area S x a b ha.le hb.le
  have hgp : 0 < highWeight U μ s := by
    rw [hArea] at hG
    exact (by positivity : 0 < 2*(a*b)).trans_le hG
  have hi : Z.im = -(Real.pi*(M/(32*Real.pi^2))*highWeight U μ s) :=
    fullLip_imaginary_exact Q μ U M s hs₀.ne'
  have hn : Z ≠ 0 := by
    have hz : Z.im < 0 := by rw [hi]; exact neg_neg_of_pos (by positivity)
    intro he
    rw [he,Complex.zero_im] at hz
    exact (lt_irrefl _) hz
  refine ⟨hn,(physical_full_high_lowerLip S M x a b δ s hx ha.le hb.le hd hg hs).inv₀ hn,?_⟩
  rw [Complex.inv_im,hi]
  unfold highClampedAbsorption μ U
  ring

#print axioms highWeight_area_lower
#print axioms fullLip_imaginary_exact
#print axioms physical_inverse_high_lowerLip

end InverseBoundary

end Physical
end
end SAQG.Release.MeasuredRealBoundary
