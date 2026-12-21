import Dynamics.MovingShearCommonMeans
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! True common momentum cutoff matching the compliance CDF logarithm
to the resolvent of the native loaded finite body. -/
namespace SAQG.Full.Dynamics.MovingShearCommonLogCutoff
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular MeasureTheory Filter Set
open MovingShearGuideCutoff MovingShearCommonMeans MovingShearUVAnchor
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 650000

variable {ι : Type*} [Fintype ι]

theorem original_compliance_log_cutoff (S : SpectralPort ι) (δ c R : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hc : 0≤c) (hR : 0<R) :
    (∫ y in Ioo (guideF S.dynamics 0) (guideF S.dynamics R),
      (1-guideCDF S.dynamics δ hd (S.dynamics_gap δ hg) y)*(y+c)⁻¹) =
      Real.log (guideF S.dynamics R+c)-Real.log (guideF S.dynamics 0+c) -
      ∫ l in Ioo (0:ℝ) R, compressedPort S.dynamics c l := by
  let P := S.dynamics
  let e := guideF P 0
  let b := guideF P R
  let h := S.dynamics_gap δ hg
  let C := guideCDF P δ hd h
  have E : 0<e := by
    rw [show e=guideF P 0 from rfl,guideF_matches P 0 le_rfl]
    apply inv_pos.2
    simpa [compressedPort] using (compressedPort_bound P 0 0 δ le_rfl le_rfl hd h).1
  have EB : e≤b := original_guide_cutoff_endpoints S δ R hd hg hR
  let W := fun y : ℝ => (y+c)⁻¹
  have WC : ContinuousOn W (Icc e b) := fun y hy =>
    ((continuousAt_id.add continuousAt_const).inv₀
      (show 0<y+c from by linarith [hy.1]).ne').continuousWithinAt
  have WI : IntegrableOn W (Ioo e b) := WC.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have CI : IntegrableOn C (Ioo e b) := original_cdf_integrable_on_finite_Ioo C e b
  have CW : IntegrableOn (fun y => C y*W y) (Ioo e b) := by
    refine CI.mul_bdd (c:=(e+c)⁻¹) (by unfold W; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have p : 0<e+c := by linarith
    have q : e+c≤y+c := add_le_add (show e<y from hy.1).le le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0≤W y from inv_nonneg.mpr (p.le.trans q))]
    exact inv_anti₀ p q
  have JW := original_compliance_cdf_finite_jacobian P δ R hd hR h W
  have GI : (∫ l in Ioo (0:ℝ) R, W (guideF P l)) =
      ∫ l in Ioo (0:ℝ) R, compressedPort P c l := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro l hl
    change (guideF P l+c)⁻¹=compressedPort P c l
    rw [guideF_matches P l hl.1.le,compressedPort_inv P c l hc hl.1.le]
  have LIN : (∫ y in Ioo e b, W y) = Real.log (b+c)-Real.log (e+c) := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le EB]
    unfold W
    rw [intervalIntegral.integral_comp_add_right (fun y : ℝ=>y⁻¹) c,
      integral_inv_of_pos (by linarith : 0<e+c) (by linarith : 0<b+c),
      Real.log_div (by linarith : b+c≠0) (by linarith : e+c≠0)]
  change (∫ y in Ioo e b, (1-C y)*W y) =
    Real.log (b+c)-Real.log (e+c)-∫ l in Ioo (0:ℝ) R, compressedPort P c l
  simp_rw [sub_mul,one_mul]
  rw [integral_sub WI CW,LIN,JW,GI]

variable [DecidableEq ι]

theorem original_compliance_log_cutoff_limit (S : SpectralPort ι) (δ c : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hc : 0≤c) :
    Tendsto (fun R : ℝ => ∫ y in Ioo (guideF S.dynamics 0) (guideF S.dynamics R),
      (1-guideCDF S.dynamics δ hd (S.dynamics_gap δ hg) y)*(y+c)⁻¹) atTop
      (𝓝 ((∑ i, (loadedPort S c hc).p i*Real.log ((loadedPort S c hc).mass i))
        -Real.log (guideF S.dynamics 0+c))) := by
  let P := S.dynamics
  have T := ((original_compliance_inverse_offset_limit S).add_const c).div_atTop tendsto_id
  have T' := T.const_add (1:ℝ)
  simp only [add_zero] at T'
  have Q := (Real.continuousAt_log one_ne_zero).tendsto.comp T'
  simp only [Real.log_one] at Q
  have D : Tendsto (fun R : ℝ => Real.log (guideF P R+c)-Real.log R) atTop (𝓝 0) := by
    apply Q.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R r
    have p : 0<guideF P R+c := by
      have H := (compressedPort_bound P 0 R δ le_rfl r.le hd (S.dynamics_gap δ hg)).1
      have HP : 0<guideF P R := by
        rw [guideF_matches P R r.le]
        exact inv_pos.2 (by simpa [compressedPort] using H)
      linarith
    change Real.log (1+(guideF P R-R+c)/R)=Real.log (guideF P R+c)-Real.log R
    rw [←Real.log_div p.ne' r.ne']
    congr 1
    field_simp [r.ne']
    ring
  have K := (D.add (original_loaded_log_renormalized_limit S c hc)).sub_const
    (Real.log (guideF P 0+c))
  simp only [zero_add] at K
  apply K.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R r
  change (Real.log (guideF P R+c)-Real.log R)+
    (Real.log R-(∫ l in Ioo (0:ℝ) R, compressedPort P c l))-
     Real.log (guideF P 0+c)=_
  rw [original_compliance_log_cutoff S δ c R hd hg hc r]
  ring

#print axioms original_compliance_log_cutoff
#print axioms original_compliance_log_cutoff_limit
end
end SAQG.Full.Dynamics.MovingShearCommonLogCutoff
