import Dynamics.Section16StaticIntegral
import Dynamics.OrderPoleRadial
import Dynamics.RingHeat

/-! Eq. pole:positive for the original reciprocal gap probe. The
AxialGapMeasure is the exact θ-averaged tensor gap law of Eq. pole:record.
This identifies its response with the measured-guide half-line trace. -/
namespace SAQG.Full.Dynamics.Section16PoleCalibration
open MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum
open SAQG.Full.Dynamics.Section16StaticTrace SAQG.Full.Dynamics.Section16StaticIntegral
open scoped ENNReal Interval
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem axial_gap_probe (S : SpectralPort ι) (B δ t : ℝ) (c : LoadRange B)
    (hd : 0<δ) (ht : 0≤t) (hg : ∀ i, δ≤S.mass i^2) :
    (∫ y, (y+t)⁻¹ ∂axialGapKernel S B c) =
      ∫ l, (compressedPort S.dynamics c.val (l+t))^2 ∂ringTime := by
  let P := loadedPort S c.val c.property.1
  let f : ℝ→ℝ := fun y=>(y+t)⁻¹
  let F (ij : ι×ι) (u : ℝ) := f (mix u (P.mass ij.1) (P.mass ij.2))
  let W (ij : ι×ι) := loadedPairWeight S c.val c.property.1 ij.1 ij.2
  have hPos (ij : ι×ι) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      0<mix u (P.mass ij.1) (P.mass ij.2)+t :=
    add_pos_of_pos_of_nonneg (mix_pos _ _ _ (P.positive _) (P.positive _) hu) ht
  have hI (ij : ι×ι) : IntervalIntegrable (F ij) volume 0 1 := by
    have hC : ContinuousOn (F ij) (Icc (0:ℝ) 1) := by
      unfold F f
      refine (show ContinuousOn (fun u=>mix u (P.mass ij.1) (P.mass ij.2)+t) (Icc (0:ℝ) 1) by
        unfold mix; fun_prop).inv₀ (fun u hu=>(hPos ij u hu).ne')
    exact hC.intervalIntegrable_of_Icc zero_le_one
  have hMeas : Measurable f := by unfold f; fun_prop
  have hn : 0≤ᵐ[axialGapKernel S B c] f := by
    filter_upwards [axialGapKernel_gap S B δ c hg] with y hy
    exact (inv_pos.2 (add_pos_of_pos_of_nonneg (hd.trans_le hy) ht)).le
  have hF (ij : ι×ι) : 0≤ᵐ[parameterMeasure] F ij := by
    filter_upwards [parameter_ae] with u hu
    exact (inv_pos.2 (hPos ij u ⟨hu.1.le,hu.2.le⟩)).le
  have hW (ij : ι×ι) : 0≤W ij := loadedPairWeight_nonneg S _ _ _ _
  have hCoef (ij : ι×ι) : 0≤W ij*(∫ u, F ij u ∂parameterMeasure) :=
    mul_nonneg (hW ij) (integral_nonneg_of_ae (hF ij))
  let g := fun y=>ENNReal.ofReal (f y)
  have hG : Measurable g := ENNReal.measurable_ofReal.comp hMeas
  rw [integral_eq_lintegral_of_nonneg_ae hn hMeas.aestronglyMeasurable,
    axialGapKernel,Kernel.map_apply _ massSquaredMix_measurable]
  change (∫⁻ y, g y ∂Measure.map massSquaredMix (pairSamplingKernel S B c)).toReal=_
  rw [lintegral_map hG massSquaredMix_measurable,
    lintegral_samplingKernel S B c (fun q=>g (massSquaredMix q)) (hG.comp massSquaredMix_measurable)]
  change (∑ ij, ENNReal.ofReal (W ij)*
    ∫⁻ u, ENNReal.ofReal (F ij u) ∂parameterMeasure).toReal=_
  have hsum (ij : ι×ι) :
      ENNReal.ofReal (W ij)*(∫⁻ u, ENNReal.ofReal (F ij u) ∂parameterMeasure) =
        ENNReal.ofReal (W ij*(∫ u, F ij u ∂parameterMeasure)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (show Integrable (F ij) parameterMeasure from
      (hI ij).1) (hF ij),← ENNReal.ofReal_mul (hW ij)]
  simp_rw [hsum,← ENNReal.ofReal_sum_of_nonneg (fun ij _=>hCoef ij)]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun ij _=>hCoef ij),Fintype.sum_prod_type,
    loadedPole_radial_shift S c.val δ t c.property.1 hd ht hg]
  change (∑ i, ∑ j, (P.p i*P.p j)*(∫ u, F (i,j) u ∂parameterMeasure))=_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change P.p j*P.p i*(∫ u, (mix u (P.mass j) (P.mass i)+t)⁻¹ ∂parameterMeasure) =
    P.p i*P.p j*(∫ u, (mix u (P.mass j) (P.mass i)+t)⁻¹ ∂parameterMeasure)
  rw [mul_comm (P.p j) (P.p i)]

private theorem tail_square_integrable (δ : ℝ) (hd : 0<δ) :
    Integrable (fun l : ℝ=>((l+δ)^2)⁻¹) ringTime := by
  let f := fun l : ℝ=>(l^2)⁻¹
  have he : (fun l : ℝ=>l+δ) '' Ioi 0=Ioi δ := by
    ext l
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact lt_add_of_pos_left δ (mem_Ioi.1 hr)
    · intro hl
      exact ⟨l-δ,mem_Ioi.2 (sub_pos.mpr (mem_Ioi.1 hl)),sub_add_cancel _ _⟩
  have hI := (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hd).congr_fun
    (g:=f) (fun l hl=>by
      change l^(-2:ℝ)=(l^2)⁻¹
      rw [Real.rpow_neg ((hd.trans (mem_Ioi.1 hl)).le),Real.rpow_two]) measurableSet_Ioi
  have hD (l : ℝ) (_ : l∈Ioi 0) : HasDerivWithinAt (fun l : ℝ=>l+δ) 1 (Ioi 0) l :=
    ((hasDerivAt_id l).add_const δ).hasDerivWithinAt
  have H := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hD
    (add_left_injective δ).injOn f).1 (he.symm ▸ hI)
  simpa only [f,ringTime,IntegrableOn,abs_one,one_smul] using H

theorem original_collective_reciprocal_is_static_tail (S : SpectralPort ι) (x a b δ t : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<δ) (ht : 0≤t) (hg : ∀ i, δ≤S.mass i^2) :
    (∫ y, (y+t)⁻¹ ∂axialGapMeasure S x a b) =
      ∫ l, staticDensity S.dynamics x a b (l+t) ∂ringTime := by
  let B := max 0 (x+a+b)
  let μ := exposureMeasure a b
  let F : (ℝ×ℝ)×ℝ→ℝ := fun q=> (compressedPort S.dynamics (x+q.1.1+q.1.2) (q.2+t))^2
  have hF : Measurable F := by
    unfold F compressedPort
    simp only [S.dynamics_T]
    unfold SpectralPort.T SpectralPort.alpha SpectralPort.beta
    fun_prop
  have hf : Integrable (fun y : ℝ=>(y+t)⁻¹) (axialGapMeasure S x a b) := by
    refine (integrable_const δ⁻¹).mono' (by fun_prop) ?_
    filter_upwards [axialGapMeasure_gap S x a b δ hg] with y hy
    have hp : 0<y+t := hd.trans_le (by linarith)
    rw [Real.norm_of_nonneg (inv_pos.2 hp).le]
    exact inv_anti₀ hd (by linarith)
  have hμ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hL : SFinite ringTime := by unfold ringTime; infer_instance
  have hDom : Integrable (fun q : (ℝ×ℝ)×ℝ=>((q.2+δ)^2)⁻¹) (μ.prod ringTime) := by
    simpa only [one_mul] using (integrable_const (1:ℝ) (μ:=μ)).mul_prod (tail_square_integrable δ hd)
  have hBound (r : ℝ×ℝ) (hr : r.1∈Ioc 0 a ∧ r.2∈Ioc 0 b) (l : ℝ) (hl : 0<l) :
      ‖F (r,l)‖≤((l+δ)^2)⁻¹ := by
    have hc : 0≤x+r.1+r.2 := by linarith [hr.1.1,hr.2.1]
    have H := compressedPort_bound S.dynamics (x+r.1+r.2) (l+t) δ hc
      (add_nonneg hl.le ht) hd (S.dynamics_gap δ hg)
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _),← inv_pow]
    exact pow_le_pow_left₀ H.1.le (H.2.trans (inv_anti₀ (by positivity) (by linarith))) _
  have hFᵢ : Integrable F (μ.prod ringTime) := by
    apply hDom.mono' hF.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hF.norm (by fun_prop))).2
    filter_upwards [exposure_support_inner a b] with r hr
    filter_upwards [ringTime_ae] with l hl
    exact hBound r hr l hl
  have hPoint (l : ℝ) (hl : 0<l) :
      (∫ r, F (r,l) ∂μ)=staticDensity S.dynamics x a b (l+t) := by
    have hR : Integrable (fun r=>F (r,l)) μ := by
      refine (integrable_const (((l+δ)^2)⁻¹ : ℝ)).mono'
        (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards [exposure_support_inner a b] with r hr
      exact hBound r hr l hl
    unfold μ exposureMeasure at hR ⊢
    rw [integral_prod _ hR]
    simp_rw [← intervalIntegral.integral_of_le ha,← intervalIntegral.integral_of_le hb]
    exact pointwise_calibration S.dynamics x a b (l+t) δ hb ha hx
      (add_nonneg hl.le ht) hd (S.dynamics_gap δ hg)
  calc
    _ = ∫ r, (∫ y, (y+t)⁻¹ ∂axialExposureGapKernel S x a b r) ∂μ := by
      change (∫ y, (y+t)⁻¹ ∂(axialExposureGapKernel S x a b ∘ₘ μ))=_
      change Integrable (fun y=>(y+t)⁻¹) (axialExposureGapKernel S x a b ∘ₘ μ) at hf
      rw [Measure.comp_eq_comp_const_apply] at hf ⊢
      rw [Kernel.integral_comp hf,Kernel.const_apply]
    _ = ∫ r, (∫ l, F (r,l) ∂ringTime) ∂μ := by
      apply integral_congr_ae
      filter_upwards [exposure_support_inner a b] with r hr
      unfold axialExposureGapKernel
      rw [Kernel.comap_apply,axial_gap_probe _ _ _ _ _ hd ht hg]
      have hl : x+r.1+r.2≤B := (by linarith [hr.1.2,hr.2.2] : x+r.1+r.2≤x+a+b).trans
        (le_max_right _ _)
      have hh : 0≤x+r.1+r.2 := by linarith [hr.1.1,hr.2.1]
      simp only [clippedLoad,F]
      rw [min_eq_right hl,max_eq_right hh]
    _ = ∫ l, (∫ r, F (r,l) ∂μ) ∂ringTime :=
      (integral_prod _ hFᵢ).symm.trans (integral_prod_symm _ hFᵢ)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ringTime_ae] with l hl
      exact hPoint l hl

#print axioms axial_gap_probe
#print axioms original_collective_reciprocal_is_static_tail
end
end SAQG.Full.Dynamics.Section16PoleCalibration
