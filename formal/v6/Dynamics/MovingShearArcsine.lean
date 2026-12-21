import Release.Threshold

/-! §30 (pw:invert): exact arcsine composition kernel by a real open
interval Jacobian. Endpoint singularities are not evaluated as a
pointwise finite integrand. -/
namespace SAQG.Full.Dynamics.MovingShearArcsine
open MeasureTheory Set Real
open scoped Interval ENNReal
noncomputable section
set_option maxHeartbeats 900000

def arcade (t h u : ℝ) : ℝ := (Real.sqrt (u-t)*Real.sqrt (h-u))⁻¹

private def chart (t h θ : ℝ) : ℝ := t+(h-t)*(Real.sin θ)^2

private theorem chart_strict (t h : ℝ) (ht : t<h) :
    StrictMonoOn (chart t h) (Ioo (0:ℝ) (Real.pi/2)) := by
  intro a ha b hb hab
  have ha' : a ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [ha.1,Real.pi_pos],ha.2.le⟩
  have hb' : b ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [hb.1,Real.pi_pos],hb.2.le⟩
  have hs := Real.strictMonoOn_sin ha' hb' hab
  have hz : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha.1.le (by linarith [ha.2,Real.pi_pos])
  simpa [chart,add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs hz (by norm_num : (2:ℕ)≠0)) (sub_pos.mpr ht)) t

private theorem chart_image (t h : ℝ) (ht : t<h) :
    chart t h '' Ioo (0:ℝ) (Real.pi/2) = Ioo t h := by
  have hθ : (0:ℝ) < Real.pi/2 := by positivity
  have hchart : Continuous (chart t h) := by unfold chart; fun_prop
  have hstrict : StrictMonoOn (chart t h) (Icc (0:ℝ) (Real.pi/2)) := by
    intro a ha b hb hab
    have ha' : a ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [ha.1,Real.pi_pos],ha.2⟩
    have hb' : b ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [hb.1,Real.pi_pos],hb.2⟩
    have hs := Real.strictMonoOn_sin ha' hb' hab
    have hz : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2,Real.pi_pos])
    simpa [chart,add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs hz (by norm_num : (2:ℕ)≠0)) (sub_pos.mpr ht)) t
  have hA : chart t h 0=t := by simp [chart]
  have hB : chart t h (Real.pi/2)=h := by simp [chart]
  ext u
  constructor
  · rintro ⟨y,hy,rfl⟩
    have ha := hstrict ⟨le_rfl,hθ.le⟩ (Ioo_subset_Icc_self hy) hy.1
    have hb := hstrict (Ioo_subset_Icc_self hy) ⟨hθ.le,le_rfl⟩ hy.2
    rw [hA] at ha; rw [hB] at hb
    exact ⟨ha,hb⟩
  · intro hu
    have he : u ∈ Icc (chart t h 0) (chart t h (Real.pi/2)) := by
      rw [hA,hB]; exact Ioo_subset_Icc_self hu
    obtain ⟨y,hy,heq⟩ := intermediate_value_Icc hθ.le hchart.continuousOn he
    have hy' : y ∈ Ioo (0:ℝ) (Real.pi/2) := by
      constructor
      · apply hy.1.lt_of_ne
        intro hz
        rw [← hz,hA] at heq
        exact hu.1.ne heq
      · apply hy.2.lt_of_ne
        intro hz
        rw [hz,hB] at heq
        exact hu.2.ne heq.symm
    exact ⟨y,hy',heq⟩

private theorem chart_derivative (t h θ : ℝ) :
    HasDerivWithinAt (chart t h) (2*(h-t)*Real.sin θ*Real.cos θ)
      (Ioo (0:ℝ) (Real.pi/2)) θ := by
  have H := (((Real.hasDerivAt_sin θ).pow 2).const_mul (h-t)).const_add t
  apply HasDerivAt.hasDerivWithinAt
  convert H using 1
  · rfl
  · norm_num; ring

private theorem chart_product (t h θ : ℝ) (ht : t<h)
    (hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2)) :
    |2*(h-t)*Real.sin θ*Real.cos θ| • arcade t h (chart t h θ) = 2 := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have hc : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hθ.1],hθ.2⟩
  have hd : 0 < h-t := sub_pos.mpr ht
  have A : chart t h θ-t=(h-t)*(Real.sin θ)^2 := by unfold chart; ring
  have B : h-chart t h θ=(h-t)*(Real.cos θ)^2 := by
    unfold chart
    linear_combination -(h-t)*Real.sin_sq_add_cos_sq θ
  rw [arcade,A,B,Real.sqrt_mul hd.le,Real.sqrt_mul hd.le,Real.sqrt_sq_eq_abs,
    Real.sqrt_sq_eq_abs,abs_of_pos hs,abs_of_pos hc,abs_of_pos (by positivity),smul_eq_mul]
  have hp := (Real.sqrt_pos.mpr hd).ne'
  have H : Real.sqrt (h-t)*Real.sqrt (h-t)=h-t := by rw [← pow_two,Real.sq_sqrt hd.le]
  rw [show (Real.sqrt (h-t)*Real.sin θ)*(Real.sqrt (h-t)*Real.cos θ)=
    (Real.sqrt (h-t)*Real.sqrt (h-t))*(Real.sin θ*Real.cos θ) by ring,H]
  field_simp [hd.ne',hs.ne',hc.ne']

theorem original_arcsine_kernel_integrable (t h : ℝ) (ht : t<h) :
    IntegrableOn (arcade t h) (Ioo t h) := by
  have H := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo (fun θ _ => chart_derivative t h θ)
    (chart_strict t h ht).injOn (arcade t h)
  rw [chart_image t h ht] at H
  apply H.mpr
  have hI : IntegrableOn (fun _ : ℝ => (2:ℝ)) (Icc (0:ℝ) (Real.pi/2)) :=
    continuous_const.continuousOn.integrableOn_Icc
  exact (hI.mono_set Ioo_subset_Icc_self).congr_fun
    (fun θ hθ => (chart_product t h θ ht hθ).symm) measurableSet_Ioo

theorem original_arcsine_kernel_exact (t h : ℝ) (ht : t<h) :
    (∫ u in Ioo t h, arcade t h u) = Real.pi := by
  have H := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo (fun θ _ => chart_derivative t h θ)
    (chart_strict t h ht).injOn (arcade t h)
  rw [chart_image t h ht] at H
  rw [H,setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => chart_product t h θ ht hθ),
    setIntegral_const,Measure.real,Real.volume_Ioo]
  simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi/2 by positivity),smul_eq_mul]

#print axioms original_arcsine_kernel_integrable
#print axioms original_arcsine_kernel_exact
end
end SAQG.Full.Dynamics.MovingShearArcsine
