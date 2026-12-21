import Release.Threshold
import Release.FirstBandProfile
import Dynamics.MixedPairBoundary

/-! §30, (pw:ratio), (pw:test). Exact first-window optical normalization
and its first beta moment, including the strict specimen inequalities. -/
namespace SAQG.Full.Dynamics.MovingShearBeta
open SAQG.Release.Threshold SAQG.Release.FirstBandProfile
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal
noncomputable section
set_option maxHeartbeats 850000

private theorem reflected_image :
    (fun v : ℝ => 1-v^2) '' Ioo (0:ℝ) 1 = Ioo (0:ℝ) 1 := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨?_,by nlinarith [pow_pos hv.1 2]⟩
    have H := mul_pos (sub_pos.mpr hv.2) (show 0 < 1+v by linarith [hv.1])
    nlinarith
  · intro hu
    let v := Real.sqrt (1-u)
    have hp : 0 < v := Real.sqrt_pos.mpr (sub_pos.mpr hu.2)
    have hs : v^2=1-u := Real.sq_sqrt (sub_pos.mpr hu.2).le
    have hl : v<1 := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ v+1 by positivity),hu.1]
    exact ⟨v,⟨hp,hl⟩,by linarith⟩

private theorem reflected_inj : InjOn (fun v : ℝ => 1-v^2) (Ioo (0:ℝ) 1) := by
  intro a ha b hb h
  exact (sq_eq_sq₀ ha.1.le hb.1.le).mp (by linarith : a^2=b^2)

private theorem reflected_deriv (v : ℝ) :
    HasDerivWithinAt (fun u : ℝ => 1-u^2) (-(2*v)) (Ioo (0:ℝ) 1) v := by
  simpa using ((hasDerivAt_pow 2 v).const_sub 1).hasDerivWithinAt

private theorem beta_moment_transformed (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
    |-(2*v)| • ((1-v^2)*betaWeight (1-v^2)) = 2*(1-v^2)^2 := by
  rw [abs_neg,abs_of_nonneg (show 0 ≤ 2*v from mul_nonneg (by norm_num) hv.1.le), smul_eq_mul,betaWeight,
     show 1-(1-v^2)=v^2 by ring,Real.sqrt_sq_eq_abs,abs_of_pos hv.1]
  field_simp [hv.1.ne']

theorem original_weighted_beta_integrable :
    IntegrableOn (fun ξ : ℝ => ξ*betaWeight ξ) (Ioo (0:ℝ) 1) := by
  have H := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun v _ => reflected_deriv v) reflected_inj (fun ξ : ℝ => ξ*betaWeight ξ)
  rw [reflected_image] at H
  apply H.mpr
  have hP : IntegrableOn (fun v : ℝ => 2*(1-v^2)^2) (Icc (0:ℝ) 1) :=
    (show Continuous (fun v : ℝ => 2*(1-v^2)^2) by fun_prop).continuousOn.integrableOn_Icc
  exact (hP.mono_set Ioo_subset_Icc_self).congr_fun
    (fun v hv => (beta_moment_transformed v hv).symm) measurableSet_Ioo

/-- Exact ∫ ξ²/√(1−ξ) = 16/15, hence its normalized beta mean 4/5. -/
theorem original_beta_first_moment :
    (∫ ξ in Ioo (0:ℝ) 1, ξ*betaWeight ξ) = 16/15 := by
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun v _ => reflected_deriv v) reflected_inj (fun ξ : ℝ => ξ*betaWeight ξ)
  rw [reflected_image] at H
  rw [H,setIntegral_congr_fun measurableSet_Ioo beta_moment_transformed,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h (v : ℝ) :
      HasDerivAt (fun v : ℝ => 2*(v-2*v^3/3+v^5/5)) (2*(1-v^2)^2) v := by
    have H₁ := ((((hasDerivAt_id v).sub
      (((hasDerivAt_id v).pow 3).const_mul 2 |>.div_const 3)).add
      (((hasDerivAt_id v).pow 5).div_const 5)).const_mul 2)
    convert H₁ using 1 <;> simp only [id_eq,Pi.add_apply,Pi.sub_apply,Pi.pow_apply] <;> norm_num <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h v)
    ((show Continuous (fun v : ℝ => 2*(1-v^2)^2) by fun_prop).intervalIntegrable 0 1)]
  norm_num

theorem original_normalized_beta_mean :
    (3/4:ℝ)*(∫ ξ in Ioo (0:ℝ) 1, ξ*betaWeight ξ) = 4/5 := by
  rw [original_beta_first_moment]
  norm_num

def literalPoleOpening (lo M d : ℝ) : ℝ :=
  M*Real.sqrt (lo+d)/(96*Real.pi)*(d*Real.sqrt d)

/-- Exact Eq. (pw:ratio) for the physical first-window profile. Only
the already established 11-branch local density needs to be supplied. -/
theorem original_first_profile_pole_ratio (R : ℝ → ℝ) (lo M d : ℝ)
    (hlo : 0 < lo) (hM : 0 < M) (hd : 0 < d) :
    clampedPairAbsorption (density R lo) M (lo+d) / literalPoleOpening lo M d =
      (3/4:ℝ)*(∫ ξ in Ioo (0:ℝ) 1, betaWeight ξ*R (d*ξ/4)) := by
  unfold clampedPairAbsorption
  rw [density_normalization R lo M (lo+d) hlo (by linarith),show lo+d-lo=d by ring,
    loaded_cut_exact R lo M d hd]
  unfold literalPoleOpening
  have hp := (Real.sqrt_pos.mpr (add_pos hlo hd)).ne'
  have hq := (Real.sqrt_pos.mpr hd).ne'
  field_simp [Real.pi_ne_zero,hM.ne',hd.ne',hp,hq]
  ring

def specimenFactor (t : ℝ) : ℝ := 1-t/(1-2*t+2*t^2)

private theorem specimen_den_pos (t : ℝ) : 0 < 1-2*t+2*t^2 := by
  nlinarith [sq_nonneg (2*t-1)]

private theorem specimen_pointwise (ξ : ℝ) (hξ : ξ ∈ Ioo (0:ℝ) 1) :
    1-(2/5:ℝ)*ξ < specimenFactor (ξ/4) ∧
      specimenFactor (ξ/4) < 1-ξ/4 := by
  let t := ξ/4
  have ht : 0 < t := div_pos hξ.1 (by norm_num)
  have ht' : t < 1/4 := by dsimp [t]; linarith [hξ.2]
  have hD := specimen_den_pos t
  have hA : (5/8:ℝ) < 1-2*t+2*t^2 := by
    nlinarith [mul_pos (sub_pos.mpr ht') (show 0 < 3/4-t by linarith)]
  have hB : 1-2*t+2*t^2 < 1 := by
    nlinarith [mul_pos ht (show 0 < 1-t by linarith)]
  unfold specimenFactor
  change 1-(2/5:ℝ)*ξ < 1-t/(1-2*t+2*t^2) ∧
    1-t/(1-2*t+2*t^2) < 1-ξ/4
  constructor
  · have h := (div_lt_iff₀ hD).2 (show t < (8*t/5)*(1-2*t+2*t^2) by
      nlinarith [mul_pos ht (sub_pos.mpr hA)])
    dsimp [t] at h
    linarith
  · have h := (lt_div_iff₀ hD).2 (show t*(1-2*t+2*t^2) < t by
      exact mul_lt_of_lt_one_right ht hB)
    dsimp [t] at h
    linarith

private theorem specimen_integrable :
    IntegrableOn (fun ξ : ℝ => betaWeight ξ*specimenFactor (ξ/4)) (Ioo (0:ℝ) 1) := by
  have hm : Measurable (fun ξ : ℝ => betaWeight ξ*specimenFactor (ξ/4)) := by
    unfold betaWeight specimenFactor; fun_prop
  refine beta_weight_integrable.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo] with ξ hξ
  have hp := specimen_pointwise ξ hξ
  have hb : 0 ≤ betaWeight ξ := div_nonneg hξ.1.le (Real.sqrt_nonneg _)
  have hc : 0 ≤ specimenFactor (ξ/4) := by linarith [hp.1,hξ.2]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hb hc)]
  exact mul_le_of_le_one_right hb (by linarith [hp.2,hξ.1])

private theorem strict_integral_compare (f g : ℝ → ℝ)
    (hf : IntegrableOn f (Ioo (0:ℝ) 1)) (hg : IntegrableOn g (Ioo (0:ℝ) 1))
    (h : ∀ ξ ∈ Ioo (0:ℝ) 1, f ξ < g ξ) :
    (∫ ξ in Ioo (0:ℝ) 1, f ξ) < ∫ ξ in Ioo (0:ℝ) 1, g ξ := by
  have hμ : (volume.restrict (Ioo (0:ℝ) 1)) (Function.support (fun ξ => g ξ-f ξ)) ≠ 0 := by
    have hsub : Ioo (0:ℝ) 1 ⊆ Function.support (fun ξ => g ξ-f ξ) :=
      fun ξ hξ => (sub_pos.mpr (h ξ hξ)).ne'
    have hIso : (volume.restrict (Ioo (0:ℝ) 1)) (Ioo (0:ℝ) 1) = 1 := by
      rw [Measure.restrict_apply measurableSet_Ioo,inter_self,Real.volume_Ioo]
      norm_num
    have hm := measure_mono (μ:=volume.restrict (Ioo (0:ℝ) 1)) hsub
    rw [hIso] at hm
    exact (lt_of_lt_of_le (show 0 < (1:ℝ≥0∞) by norm_num) hm).ne' 
  have hNon : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun ξ => g ξ-f ξ := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with ξ hξ
    exact (sub_pos.mpr (h ξ hξ)).le
  have hp := (integral_pos_iff_support_of_nonneg_ae hNon (hg.sub hf)).2 (pos_iff_ne_zero.mpr hμ)
  rw [integral_sub hg hf] at hp
  exact sub_pos.mp hp

private theorem linear_beta_integral (c : ℝ) :
    (∫ ξ in Ioo (0:ℝ) 1, betaWeight ξ*(1-c*ξ)) = 4/3-c*(16/15) := by
  have h (ξ : ℝ) : betaWeight ξ*(1-c*ξ) = betaWeight ξ-c*(ξ*betaWeight ξ) := by ring
  simp_rw [h]
  rw [integral_sub beta_weight_integrable (original_weighted_beta_integrable.const_mul _),
    integral_const_mul,beta_weight_mass,original_beta_first_moment]

private theorem linear_beta_integrable (c : ℝ) :
    IntegrableOn (fun ξ => betaWeight ξ*(1-c*ξ)) (Ioo (0:ℝ) 1) := by
  conv => congr; ext ξ; rw [show betaWeight ξ*(1-c*ξ)=betaWeight ξ-c*(ξ*betaWeight ξ) by ring]
  exact beta_weight_integrable.sub (original_weighted_beta_integrable.const_mul _)

theorem original_specimen_strict_beta_contrast :
    17/25 < (3/4:ℝ)*(∫ ξ in Ioo (0:ℝ) 1, betaWeight ξ*specimenFactor (ξ/4)) ∧
    (3/4:ℝ)*(∫ ξ in Ioo (0:ℝ) 1, betaWeight ξ*specimenFactor (ξ/4)) < 4/5 := by
  have hβ (ξ : ℝ) (hξ : ξ ∈ Ioo (0:ℝ) 1) : 0 < betaWeight ξ :=
    div_pos hξ.1 (Real.sqrt_pos.mpr (sub_pos.mpr hξ.2))
  have hL := strict_integral_compare _ _ (linear_beta_integrable (2/5)) specimen_integrable
    (fun ξ hξ => mul_lt_mul_of_pos_left (specimen_pointwise ξ hξ).1 (hβ ξ hξ))
  have hU := strict_integral_compare _ _ specimen_integrable (linear_beta_integrable (1/4))
    (fun ξ hξ => by
      rw [show (1/4:ℝ)*ξ = ξ/4 by ring]
      exact mul_lt_mul_of_pos_left (specimen_pointwise ξ hξ).2 (hβ ξ hξ))
  rw [linear_beta_integral] at hL hU
  constructor <;> linarith

#print axioms original_weighted_beta_integrable
#print axioms original_beta_first_moment
#print axioms original_normalized_beta_mean
#print axioms original_first_profile_pole_ratio
#print axioms original_specimen_strict_beta_contrast
end
end SAQG.Full.Dynamics.MovingShearBeta
