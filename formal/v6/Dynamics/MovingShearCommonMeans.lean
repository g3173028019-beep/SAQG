import Dynamics.MovingShearGuideCutoff
import Dynamics.MovingShearUVAnchor

/-! Exact source UV first-mean normalization on the genuine cutoff. -/
namespace SAQG.Full.Dynamics.MovingShearCommonMeans
open SAQG.Quantum MeasureTheory Set Filter
open MovingShearGuideCutoff
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 500000

variable {ι : Type*} [Fintype ι]

private theorem scaled_resolvent_limit (m : ℝ) :
    Tendsto (fun l : ℝ => l*(l+m)⁻¹) atTop (𝓝 1) := by
  have H : Tendsto (fun l : ℝ=>1+m/l) atTop (𝓝 1) := by
    simpa only [add_zero,id_eq] using ((tendsto_const_nhds (x:=m)).div_atTop tendsto_id).const_add (1:ℝ)
  have H' := H.inv₀ one_ne_zero
  rw [inv_one] at H'
  apply H'.congr'
  filter_upwards [eventually_gt_atTop (1+|m|)] with l hl
  have hp : 0<l := by linarith [abs_nonneg m]
  change (1+m/l)⁻¹=l*(l+m)⁻¹
  rw [show 1+m/l=(l+m)/l by field_simp [hp.ne'],inv_div,div_eq_mul_inv]

theorem original_compliance_inverse_offset_limit (S : SpectralPort ι) :
    Tendsto (fun l : ℝ => guideF S.dynamics l-l) atTop (𝓝 (∑ i, S.w i*S.mass i^2)) := by
  let r := fun l i => l*(l+S.mass i^2)⁻¹
  let a := fun l => ∑ i, (S.w i*S.mass i^2)*r l i
  let b := fun l => ∑ i, S.w i*r l i
  have ha : Tendsto a atTop (𝓝 (∑ i, S.w i*S.mass i^2)) := by
    apply tendsto_finsetSum
    intro i _
    simpa [r] using (scaled_resolvent_limit (S.mass i^2)).const_mul (S.w i*S.mass i^2)
  have hb : Tendsto b atTop (𝓝 1) := by
    rw [← S.w_unit]
    apply tendsto_finsetSum
    intro i _
    simpa [r] using (scaled_resolvent_limit (S.mass i^2)).const_mul (S.w i)
  have H := ha.div hb one_ne_zero
  rw [div_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  let t := S.T l
  have hT : t=∑ i, S.w i/(l+S.mass i^2) := S.exact_positive_decomposition l hl.le
  have he (i : ι) : 0<l+S.mass i^2 := by positivity
  have hNZ : 0<t := by
    have hv : ∃ i, 0<S.w i := by
      by_contra! hx
      have hz (i : ι) : S.w i=0 := le_antisymm (hx i) (S.w_nonneg i)
      simpa [hz] using S.w_unit
    obtain ⟨i,hi⟩ := hv
    rw [hT]
    exact Finset.sum_pos' (fun i _ => div_nonneg (S.w_nonneg i) (he i).le)
      ⟨i,Finset.mem_univ _,div_pos hi (he i)⟩
  have hb' : b l=l*t := by
    rw [hT,Finset.mul_sum]
    unfold b r
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ha' : a l=l*(1-l*t) := by
    rw [hT,Finset.mul_sum,← S.w_unit,← Finset.sum_sub_distrib,Finset.mul_sum]
    unfold a r
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(he i).ne']
    ring
  rw [guideF_matches S.dynamics l hl.le,S.dynamics_T]
  change a l/b l=t⁻¹-l
  rw [hb',ha']
  field_simp [hl.ne',hNZ.ne']

theorem original_guide_cutoff_endpoints (S : SpectralPort ι) (δ R : ℝ)
    (hδ : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hR : 0<R) :
    guideF S.dynamics 0≤guideF S.dynamics R := by
  have mid : (R/2:ℝ)∈Ioo 0 R := ⟨by linarith,by linarith⟩
  have H : guideF S.dynamics (R/2) ∈ guideF S.dynamics '' Ioo (0:ℝ) R :=
    mem_image_of_mem _ mid
  rw [original_guide_image_open_cutoff S.dynamics δ R hδ hR (S.dynamics_gap δ hg)] at H
  exact H.1.le.trans H.2.le

theorem original_cdf_integrable_on_finite_Ioo (C : StieltjesFunction ℝ) (lo hi : ℝ) :
    IntegrableOn C (Ioo lo hi) := by
  refine (integrable_const (|C lo|+|C hi|)).mono' C.mono.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith [C.mono hy.1.le,neg_abs_le (C lo),abs_nonneg (C hi)],
    by linarith [C.mono hy.2.le,le_abs_self (C hi),abs_nonneg (C lo)]⟩

theorem original_truncated_compliance_missing_mass (S : SpectralPort ι) (δ R : ℝ)
    (hδ : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hR : 0<R) :
    (∫ y in Ioo (guideF S.dynamics 0) (guideF S.dynamics R),
      1-guideCDF S.dynamics δ hδ (S.dynamics_gap δ hg) y) =
      guideF S.dynamics R-guideF S.dynamics 0-R := by
  let lo := guideF S.dynamics 0
  let hi := guideF S.dynamics R
  let C := guideCDF S.dynamics δ hδ (S.dynamics_gap δ hg)
  have hJ : lo≤hi := original_guide_cutoff_endpoints S δ R hδ hg hR
  have hC : IntegrableOn C (Ioo lo hi) := original_cdf_integrable_on_finite_Ioo C lo hi
  have hI : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo lo hi) :=
    (continuous_const.continuousOn.integrableOn_Icc :
      IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc lo hi)).mono_set Ioo_subset_Icc_self
  rw [integral_sub hI hC,setIntegral_const,Measure.real,Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hJ),smul_eq_mul,mul_one,
    original_compliance_cdf_cutoff_length S.dynamics δ R hδ hR (S.dynamics_gap δ hg)]

#print axioms original_compliance_inverse_offset_limit
#print axioms original_guide_cutoff_endpoints
#print axioms original_cdf_integrable_on_finite_Ioo
#print axioms original_truncated_compliance_missing_mass
end
end SAQG.Full.Dynamics.MovingShearCommonMeans
