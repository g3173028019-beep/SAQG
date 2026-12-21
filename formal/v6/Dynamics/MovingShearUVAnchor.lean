import Dynamics.LowestLoadedRayleigh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! §30 high-side ingredients: the exact first spectral moment of
the actual loaded port and a finite-cutoff logarithmic primitive of
that very same measured Euclidean resolvent. -/
namespace SAQG.Full.Dynamics.MovingShearUVAnchor
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open MeasureTheory Set Filter Matrix
open scoped Matrix Topology BigOperators Interval
noncomputable section
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_first_loaded_mass_moment (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) :
    (∑ i, (loadedPort S c hc).p i*(loadedPort S c hc).mass i) =
      (∑ i, S.w i*S.mass i^2)+c := by
  let e := spectralColumn S
  have he : e ⬝ᵥ e=1 := by
    unfold e dotProduct
    simp_rw [← pow_two]
    exact spectralColumn_unit S
  have hE := energy_difference S 0 c e
  rw [sub_zero,he,one_pow,mul_one] at hE
  have h0 : energy S 0 e = ∑ i, S.w i*S.mass i^2 := by
    unfold energy loadedSquaredMass
    rw [zero_smul,add_zero]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec_diagonal,← spectralColumn_sq S i]
    change e i*(S.mass i^2*e i)=(e i)^2*S.mass i^2
    ring
  rw [h0,energy_spectral S c hc e] at hE
  have hC (i : ι) : (frameCoord S c hc e i)^2=(loadedPort S c hc).p i := by
    rw [frameCoord_apply,loaded_weight_overlap,dotProduct_comm]
  have hS : (∑ i, (loadedPort S c hc).mass i*(frameCoord S c hc e i)^2)
      = (∑ i, (loadedPort S c hc).p i*(loadedPort S c hc).mass i) := by
    simp_rw [hC]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hS] at hE
  linarith

private theorem static_inv_integrable (y R : ℝ) (hy : 0<y) :
    IntegrableOn (fun l : ℝ => (l+y)⁻¹) (Ioo (0:ℝ) R) := by
  have hC : ContinuousOn (fun l : ℝ => (l+y)⁻¹) (Icc 0 R) := fun l hl =>
    ((continuousAt_id.add continuousAt_const).inv₀ (add_pos_of_nonneg_of_pos hl.1 hy).ne').continuousWithinAt
  exact hC.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem static_inv_integral (y R : ℝ) (hy : 0<y) (hR : 0≤R) :
    (∫ l in Ioo (0:ℝ) R, (l+y)⁻¹) = Real.log (R+y)-Real.log y := by
  have hC : ContinuousOn (fun l : ℝ => (l+y)⁻¹) (Icc 0 R) := fun l hl =>
    ((continuousAt_id.add continuousAt_const).inv₀ (add_pos_of_nonneg_of_pos hl.1 hy).ne').continuousWithinAt
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hR]
  have hD (l : ℝ) (hl : l∈uIcc 0 R) : HasDerivAt (fun l : ℝ => Real.log (l+y)) (l+y)⁻¹ l := by
    rw [uIcc_of_le hR] at hl
    have H := (Real.hasDerivAt_log (add_pos_of_nonneg_of_pos hl.1 hy).ne').comp l ((hasDerivAt_id l).add_const y)
    change HasDerivAt (fun l : ℝ=>Real.log (l+y)) _ l at H
    simpa only [id_eq,mul_one] using H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hC.intervalIntegrable_of_Icc hR),zero_add]

theorem original_loaded_resolvent_log_primitive (S : SpectralPort ι) (c R : ℝ)
    (hc : 0≤c) (hR : 0≤R) :
    (∫ l in Ioo (0:ℝ) R, compressedPort S.dynamics c l) =
        ∑ i, (loadedPort S c hc).p i *
          (Real.log (R+(loadedPort S c hc).mass i)-Real.log ((loadedPort S c hc).mass i)) := by
  let P := loadedPort S c hc
  have eq (l : ℝ) (hl : l ∈ Ioo (0:ℝ) R) :
      compressedPort S.dynamics c l = ∑ i, P.p i*(l+P.mass i)⁻¹ := by
    simpa only [div_eq_mul_inv] using loaded_spectral_port S c l hc hl.1.le
  rw [setIntegral_congr_fun measurableSet_Ioo eq]
  rw [integral_finsetSum (f:=fun i l=>P.p i*(l+P.mass i)⁻¹) Finset.univ
    (fun i _ => (static_inv_integrable (P.mass i) R (P.positive i)).const_mul (P.p i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, static_inv_integral (P.mass i) R (P.positive i) hR]

theorem original_loaded_log_renormalized_limit (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) :
    Tendsto (fun R : ℝ => Real.log R-(∫ l in Ioo (0:ℝ) R, compressedPort S.dynamics c l))
      atTop (𝓝 (∑ i, (loadedPort S c hc).p i*Real.log ((loadedPort S c hc).mass i))) := by
  let P := loadedPort S c hc
  have hp (i : ι) : Tendsto (fun R : ℝ =>
      P.p i*(Real.log (P.mass i)-Real.log (1+P.mass i/R))) atTop
      (𝓝 (P.p i*Real.log (P.mass i))) := by
    have H : Tendsto (fun R : ℝ => 1+P.mass i/R) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x:=P.mass i)).div_atTop tendsto_id).const_add 1
    have H' := (Real.continuousAt_log one_ne_zero).tendsto.comp H
    have H'' := (tendsto_const_nhds (x:=Real.log (P.mass i))).sub H'
    simpa only [Function.comp_apply,Real.log_one,sub_zero] using H''.const_mul (P.p i)
  have H := tendsto_finsetSum Finset.univ (fun i _ => hp i)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have e : Real.log R=∑ i,P.p i*Real.log R := by rw [← Finset.sum_mul,P.p_unit,one_mul]
  rw [original_loaded_resolvent_log_primitive S c R hc hR.le,e,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hd : 0<R+P.mass i := add_pos hR (P.positive i)
  rw [show 1+P.mass i/R=(R+P.mass i)/R by field_simp [hR.ne'],Real.log_div hd.ne' hR.ne']
  ring

#print axioms original_first_loaded_mass_moment
#print axioms original_loaded_resolvent_log_primitive
#print axioms original_loaded_log_renormalized_limit
end
end SAQG.Full.Dynamics.MovingShearUVAnchor
