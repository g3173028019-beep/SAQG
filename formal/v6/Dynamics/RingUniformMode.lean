import Dynamics.RingFiniteProbe
import Dynamics.RingDirectAnti

/-! At zero probe, the same measured squared resolvent and the
signed square-root mode are not independent observables. Their
exact relation follows through the previously constructed positive
gap law, with no infinite ring manipulation at this stage. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SAQG.Quantum SAQG.Causal
open scoped ENNReal
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : SFinite ringTime := by unfold ringTime; infer_instance

private def uniformGapTest (δ k y : ℝ) : ℝ :=
  Real.pi/(2*(k^2+max δ y)^(3/2:ℝ))

private theorem uniformGapTest_continuous (δ k : ℝ) (hd : 0 < δ) :
    Continuous (uniformGapTest δ k) := by
  unfold uniformGapTest
  have hBase : Continuous (fun y : ℝ => k^2+max δ y) := by fun_prop
  have hPow := hBase.rpow_const (p:=(3/2:ℝ)) (fun _ => Or.inr (by norm_num))
  refine Continuous.div continuous_const (continuous_const.mul hPow) (fun y => ?_)
  have h : 0 < k^2+max δ y := add_pos_of_nonneg_of_pos (sq_nonneg _) (hd.trans_le (le_max_left _ _))
  exact mul_ne_zero (two_ne_zero : (2:ℝ) ≠ 0) (Real.rpow_pos_of_pos h _).ne'

private theorem uniformGapTest_nonneg (δ k y : ℝ) (hd : 0 < δ) :
    0 ≤ uniformGapTest δ k y := by
  have h : 0 < max δ y := hd.trans_le (le_max_left _ _)
  unfold uniformGapTest
  positivity

private theorem uniformGapTest_bound (δ k y : ℝ) (hd : 0 < δ) :
    ‖uniformGapTest δ k y‖ ≤ Real.pi/(2*δ^(3/2:ℝ)) := by
  have hy : 0 < max δ y := hd.trans_le (le_max_left _ _)
  have h : δ ≤ k^2+max δ y := (le_max_left _ _).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hy' := Real.rpow_le_rpow hd.le h (by norm_num : (0:ℝ) ≤ 3/2)
  unfold uniformGapTest
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (mul_le_mul_of_nonneg_left hy' (by norm_num))

private theorem uniformGapTest_integrable (δ k : ℝ) (hd : 0 < δ) (ν : Measure ℝ)
    [IsFiniteMeasure ν] : Integrable (uniformGapTest δ k) ν := by
  apply (integrable_const (Real.pi/(2*δ^(3/2:ℝ)))).mono'
  · exact (uniformGapTest_continuous δ k hd).aestronglyMeasurable
  · exact ae_of_all _ (fun y => uniformGapTest_bound δ k y hd)

private theorem axialGapKernel_uniform_test (S : SpectralPort ι) (B : ℝ) (c : LoadRange B)
    (δ k : ℝ) (hd : 0 < δ) :
    (∫ y, uniformGapTest δ k y ∂axialGapKernel S B c) =
      ∑ ij : ι×ι, loadedPairWeight S c.val c.property.1 ij.1 ij.2 *
        (∫ u in (0:ℝ)..1,
          uniformGapTest δ k (mix u ((loadedPort S c.val c.property.1).mass ij.1)
            ((loadedPort S c.val c.property.1).mass ij.2))) := by
  let P := loadedPort S c.val c.property.1
  let W := fun ij : ι×ι => loadedPairWeight S c.val c.property.1 ij.1 ij.2
  let f := fun (ij : ι×ι) u => uniformGapTest δ k (mix u (P.mass ij.1) (P.mass ij.2))
  have hP := parameter_probability
  have hF : Measurable (fun y => ENNReal.ofReal (uniformGapTest δ k y)) := by
    exact (uniformGapTest_continuous δ k hd).measurable.ennreal_ofReal
  have hI (ij : ι×ι) : Integrable (f ij) parameterMeasure := by
    apply (integrable_const (Real.pi/(2*δ^(3/2:ℝ)))).mono'
    · exact ((uniformGapTest_continuous δ k hd).comp
        (show Continuous (fun u => mix u (P.mass ij.1) (P.mass ij.2)) by unfold mix; fun_prop)).aestronglyMeasurable
    · exact ae_of_all _ (fun _ => uniformGapTest_bound δ k _ hd)
  have hN (ij : ι×ι) : 0 ≤ᵐ[parameterMeasure] f ij :=
    ae_of_all _ (fun _ => uniformGapTest_nonneg δ k _ hd)
  have hW (ij : ι×ι) : 0 ≤ W ij := loadedPairWeight_nonneg S _ _ _ _
  have H (ij : ι×ι) : ENNReal.ofReal (W ij) * (∫⁻ u, ENNReal.ofReal (f ij u) ∂parameterMeasure)
      = ENNReal.ofReal (W ij*(∫ u in (0:ℝ)..1, f ij u)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hI ij) (hN ij),
      ← ENNReal.ofReal_mul (hW ij),intervalIntegral.integral_of_le zero_le_one]
    rfl
  have hCoef (ij : ι×ι) : 0 ≤ W ij * ∫ u in (0:ℝ)..1, f ij u := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact mul_nonneg (hW ij) (integral_nonneg (fun u => uniformGapTest_nonneg δ k _ hd))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun y => uniformGapTest_nonneg δ k y hd))
      (uniformGapTest_continuous δ k hd).aestronglyMeasurable,
    axialGapKernel,Kernel.map_apply _ massSquaredMix_measurable,
    lintegral_map hF massSquaredMix_measurable]
  rw [lintegral_samplingKernel S B c (fun q => ENNReal.ofReal (uniformGapTest δ k (massSquaredMix q)))
    (hF.comp massSquaredMix_measurable)]
  change (∑ ij : ι×ι, ENNReal.ofReal (W ij)*(∫⁻ u, ENNReal.ofReal (f ij u) ∂parameterMeasure)).toReal = _
  simp_rw [H,← ENNReal.ofReal_sum_of_nonneg (fun ij _ => hCoef ij)]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun ij _ => hCoef ij))]

private theorem loadedUniformMode_test (S : SpectralPort ι) (B : ℝ) (c : LoadRange B)
    (θ l δ : ℝ) (n : ℤ) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    loadedRingProbeMode S c.val θ l 0 0 n =
      ∫ y, uniformGapTest δ (ringMomentum θ l n) y ∂axialGapKernel S B c := by
  let k := ringMomentum θ l n
  let P := loadedPort S c.val c.property.1
  rw [loadedRingProbe_mode_exact S c.val θ l 0 c.property.1 0 n,axialGapKernel_uniform_test S B c δ k hd]
  unfold loadedRingResolvedMode
  simp only [add_zero]
  refine Finset.sum_congr rfl (fun ij _ => ?_)
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have h1 : δ ≤ P.mass ij.1 := loaded_gap S c.val δ c.property.1 hg ij.1
  have h2 : δ ≤ P.mass ij.2 := loaded_gap S c.val δ c.property.1 hg ij.2
  have H1 := mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 h1)
  have H2 := mul_nonneg hu.1 (sub_nonneg.2 h2)
  have hL : δ ≤ mix u (P.mass ij.1) (P.mass ij.2) := by unfold mix; nlinarith
  change (Real.pi/2)*
      ((linePairDenominator (k^2+P.mass ij.1) (k^2+P.mass ij.2) 0 u)^(3/2:ℝ))⁻¹ =
    uniformGapTest δ k (mix u (P.mass ij.1) (P.mass ij.2))
  rw [show linePairDenominator (k^2+P.mass ij.1) (k^2+P.mass ij.2) 0 u =
    k^2+mix u (P.mass ij.1) (P.mass ij.2) by unfold linePairDenominator mix; ring]
  unfold uniformGapTest
  rw [max_eq_right hL]
  ring

private theorem loadedUniformMode_mixture (S : SpectralPort ι)
    (x a b θ l δ : ℝ) (n : ℤ) (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    (∫ q, loadedRingProbeMode S (x+q.1+q.2) θ l 0 0 n ∂exposureMeasure a b) =
      ∫ y, uniformGapTest δ (ringMomentum θ l n) y ∂axialGapMeasure S x a b := by
  let k := ringMomentum θ l n
  let K := axialExposureGapKernel S x a b
  let μ := exposureMeasure a b
  letI : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hI := uniformGapTest_integrable δ k hd (axialGapMeasure S x a b)
  change Integrable (uniformGapTest δ k) (K ∘ₘ μ) at hI
  rw [Measure.comp_eq_comp_const_apply] at hI
  change _ = ∫ y, uniformGapTest δ k y ∂(K ∘ₘ μ)
  rw [Measure.comp_eq_comp_const_apply,Kernel.integral_comp hI,Kernel.const_apply]
  apply integral_congr_ae
  filter_upwards [exposure_support_inner a b] with q hq
  unfold K axialExposureGapKernel
  rw [Kernel.comap_apply,← loadedUniformMode_test S _ _ θ l δ n hd hg]
  have hl : x+q.1+q.2 ≤ max 0 (x+a+b) :=
    (show x+q.1+q.2 ≤ x+a+b by linarith [hq.1.2,hq.2.2]).trans (le_max_right _ _)
  have hh : 0 ≤ x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
  dsimp [clippedLoad]
  rw [min_eq_right hl,max_eq_right hh]

private theorem uniformGapTest_heat (S : SpectralPort ι) (x a b k δ : ℝ)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    (∫ y, uniformGapTest δ k y ∂axialGapMeasure S x a b) =
      Real.sqrt Real.pi * ∫ t, axialModeBody S x a b k t ∂ringTime := by
  let μ := axialGapMeasure S x a b
  let F := fun t y : ℝ => t^(1/2:ℝ)*Real.exp (-t*k^2)*Real.exp (-t*y)
  have hG : ∀ᵐ y ∂μ, δ ≤ y := axialGapMeasure_gap S x a b δ hg
  have hI : Integrable (Function.uncurry F) (ringTime.prod μ) := by
    let g := fun t : ℝ => t^(1/2:ℝ)*Real.exp (-(δ*t))
    have hgI : Integrable g ringTime := by
      have H := scaledGamma_integrable (3/2) δ (by norm_num) hd
      rwa [show (3/2:ℝ)-1=1/2 by norm_num] at H
    have hG' : Integrable (fun q : ℝ×ℝ => g q.1) (ringTime.prod μ) :=
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hgI).comp_fst μ)
    refine hG'.mono' (by unfold F Function.uncurry; fun_prop) ?_
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le
      (by unfold F Function.uncurry; fun_prop) (by unfold g; fun_prop))).2 ?_
    filter_upwards [ringTime_ae] with t ht
    filter_upwards [hG] with y hy
    change ‖F t y‖ ≤ g t
    have hE₁ : Real.exp (-t*k^2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg k])
    have hE₂ : Real.exp (-t*y) ≤ Real.exp (-(δ*t)) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg ht.le (sub_nonneg.2 hy)])
    unfold F g
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ t^(1/2:ℝ)*1*Real.exp (-t*y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE₁ (by positivity)) (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hE₂ (by positivity)
  have hMode (y : ℝ) (hy : δ ≤ y) :
      uniformGapTest δ k y = Real.sqrt Real.pi * ∫ t, F t y ∂ringTime := by
    have hp : 0 < k^2+y := add_pos_of_nonneg_of_pos (sq_nonneg _) (hd.trans_le hy)
    unfold uniformGapTest
    rw [max_eq_right hy,← lineResolventSquare_exact _ hp,lineResolventSquare_laplace _ hp]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    unfold F
    rw [mul_assoc,← Real.exp_add]
    congr 1
    apply congrArg Real.exp
    ring
  calc
    _ = ∫ y, Real.sqrt Real.pi*(∫ t, F t y ∂ringTime) ∂μ :=
      integral_congr_ae (hG.mono hMode)
    _ = Real.sqrt Real.pi * ∫ t, ∫ y, F t y ∂μ ∂ringTime := by
      rw [integral_const_mul,← integral_integral_swap hI]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      unfold F axialModeBody axialHeat
      rw [integral_const_mul,← Real.sqrt_eq_rpow]
      unfold μ
      ring

/-- Exact zero-probe resolvent-square readout for every axial mode:
the integrated actual pair mode is four π times the same signed
square-root rest-work mode. -/
theorem loadedUniformMode_eq_square_root (S : SpectralPort ι)
    (x a b θ l δ : ℝ) (n : ℤ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    (∫ q, loadedRingProbeMode S (x+q.1+q.2) θ l 0 0 n ∂exposureMeasure a b) =
      4*Real.pi*axialSqrtMode S x a b (ringMomentum θ l n) := by
  rw [loadedUniformMode_mixture S x a b θ l δ n hx hd hg,
    uniformGapTest_heat S x a b _ δ hd hg,
    axialSqrtMode_heat S x a b _ δ hx ha hb hg]
  have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

#print axioms loadedUniformMode_eq_square_root
end SAQG.Full.Dynamics
