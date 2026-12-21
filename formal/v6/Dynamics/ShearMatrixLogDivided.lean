import Dynamics.ShearMatrixLogIntegral
import Dynamics.ShearUnequalSlopeComparison
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! §15.5: evaluate the actual integrated Fréchet derivative in the
true loaded eigenbasis. The coincident-eigenvalue evaluator uses an
improper primitive, not a postulated matrix-log divided difference. -/
namespace SAQG.Full.Dynamics
open Matrix MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Interval Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 750000

private theorem shift_inv_sq_integral (a : ℝ) (A : 0<a) :
    (∫ t in Ioi (0:ℝ),((a+t)⁻¹)^2)=a⁻¹ := by
  let f := fun t : ℝ=>-(t+a)⁻¹
  have D (t : ℝ) (T : t∈Ici (0:ℝ)) : HasDerivAt f (((a+t)⁻¹)^2) t := by
    have N : t+a≠0 := (add_pos_of_nonneg_of_pos T A).ne'
    have Q := (((hasDerivAt_id t).add_const a).inv N).neg
    have J : -(-1/(t+a)^2)=((a+t)⁻¹)^2 := by rw [inv_pow,add_comm a t]; ring
    rw [←J]
    change HasDerivAt (-(fun s : ℝ=>id s+a)⁻¹) (-(-1/(t+a)^2)) t
    exact Q
  have T : Tendsto (fun t : ℝ=>t+a) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have E : Tendsto f atTop (𝓝 0) := by
    simpa [f,Function.comp_def] using (tendsto_inv_atTop_zero.comp T).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' D (shifted_real_inv_sq_integrable a A) E]
  simp [f]

private theorem shift_inv_mul_integrable (a b : ℝ) (A : 0<a) (B : 0<b) :
    IntegrableOn (fun t : ℝ=>(a+t)⁻¹*(b+t)⁻¹) (Ioi 0) := by
  let d := min a b
  have D : 0<d := lt_min A B
  refine (shifted_real_inv_sq_integrable d D).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t T
  have tP : 0<t := T
  have da : d+t≤a+t := by unfold d; linarith [min_le_left a b]
  have db : d+t≤b+t := by unfold d; linarith [min_le_right a b]
  have dP : 0<d+t := add_pos D tP
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
    (inv_nonneg.mpr (add_pos A tP).le) (inv_nonneg.mpr (add_pos B tP).le))]
  exact (mul_le_mul (inv_anti₀ dP da) (inv_anti₀ dP db)
    (inv_nonneg.mpr (add_pos B tP).le) (inv_nonneg.mpr dP.le)).trans_eq (by ring)

private theorem shift_inv_difference_integral (a b : ℝ) (A : 0<a) (B : 0<b) :
    (∫ t in Ioi (0:ℝ),(a+t)⁻¹-(b+t)⁻¹)=Real.log b-Real.log a := by
  let g := fun t : ℝ=>Real.log ((t+a)/(t+b))
  have D (t : ℝ) (T : t∈Ici (0:ℝ)) :
      HasDerivAt g ((a+t)⁻¹-(b+t)⁻¹) t := by
    have N : 0<t+a := add_pos_of_nonneg_of_pos T A
    have M : 0<t+b := add_pos_of_nonneg_of_pos T B
    have Q := ((hasDerivAt_id t).add_const a).div ((hasDerivAt_id t).add_const b) M.ne'
    have L := Q.log (div_pos N M).ne'
    convert L using 1
    · rfl
    · change (a+t)⁻¹-(b+t)⁻¹=((1*(t+b)-(t+a)*1)/(t+b)^2)/((t+a)/(t+b))
      rw [add_comm a t,add_comm b t]
      field_simp [N.ne',M.ne']
  have IJ : IntegrableOn (fun t : ℝ=>(a+t)⁻¹-(b+t)⁻¹) (Ioi 0) := by
    refine ((shift_inv_mul_integrable a b A B).const_mul (b-a)).congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t T
    have tP : 0<t := T
    field_simp [(add_pos A tP).ne',(add_pos B tP).ne']
    ring
  have hq : Tendsto (fun t : ℝ=>(t+a)/(t+b)) atTop (𝓝 1) := by
    have L : Tendsto (fun t : ℝ=>(a-b)/(t+b)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x:=a-b)).div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
    apply (show Tendsto (fun t : ℝ=>1+(a-b)/(t+b)) atTop (𝓝 1) from by simpa using L.const_add 1).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t T
    field_simp [show t+b≠0 by positivity]
    ring
  have G : Tendsto g atTop (𝓝 0) := by
    simpa [g,Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hq
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' D IJ G]
  simp [g,Real.log_div A.ne' B.ne']

theorem actual_matrix_log_divided_scalar (a b : ℝ) (A : 0<a) (B : 0<b) :
    (∫ t in Ioi (0:ℝ),(a+t)⁻¹*(b+t)⁻¹)=∫ ξ in (0:ℝ)..1,(mix ξ a b)⁻¹ := by
  rw [exact_load_log_divided_difference a b 1 A B zero_lt_one]
  simp only [div_one]
  by_cases E : a=b
  · subst b
    rw [ite_eq_left (show a=a from rfl)]
    simp_rw [←pow_two]
    exact shift_inv_sq_integral a A
  · rw [ite_eq_right E]
    have H := shift_inv_difference_integral a b A B
    have Q : (∫ t in Ioi (0:ℝ),(a+t)⁻¹-(b+t)⁻¹) =
        (b-a)*(∫ t in Ioi (0:ℝ),(a+t)⁻¹*(b+t)⁻¹) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t T
      have tP : 0<t := T
      field_simp [(add_pos A tP).ne',(add_pos B tP).ne']
      ring
    apply (eq_div_iff (sub_ne_zero.2 (Ne.symm E))).2
    calc
      _ = (b-a)*(∫ t in Ioi (0:ℝ),(a+t)⁻¹*(b+t)⁻¹) := mul_comm _ _
      _ = _ := Q.symm.trans H

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
theorem shear_matrix_clm_evaluation_integrable {μ : Measure ℝ}
    {f : ℝ→(@ShearLogMat ι →L[ℂ] @ShearLogMat ι)}
    (I : Integrable f μ) (B : @ShearLogMat ι) : Integrable (fun t=>f t B) μ := by
  let EB : (@ShearLogMat ι →L[ℂ] @ShearLogMat ι) →L[ℂ] @ShearLogMat ι :=
    ContinuousLinearMap.apply ℂ (@ShearLogMat ι) B
  change Integrable (fun t=>EB (f t)) μ
  exact ContinuousLinearMap.integrable_comp (σ:=RingHom.id ℂ) (φ:=f) (μ:=μ) EB I

theorem actual_integrated_matrix_log_direction_entry (lam : ι→ℝ) (δ : ℝ) (D : 0<δ)
    (H : ∀ i,δ≤lam i) (B : @ShearLogMat ι) (i j : ι) :
    ((∫ t in Ioi (0:ℝ),shearLogIntegrandLinear (shearLoadedDiagonal lam) t) B) i j =
      B i j*((∫ ξ in (0:ℝ)..1,(mix ξ (lam i) (lam j))⁻¹):ℝ) := by
  let e := (Matrix.entryLinearMap ℂ ℂ i j : @ShearLogMat ι →ₗ[ℂ] ℂ).toContinuousLinearMap
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let L := shearLogIntegrandLinear (shearLoadedDiagonal lam)
  have I : Integrable L μ := shear_log_frechet_base_integrable lam δ D H
  have IB : Integrable (fun t=>L t B) μ := shear_matrix_clm_evaluation_integrable I B
  change e ((∫ t,L t ∂μ) B)=_
  rw [ContinuousLinearMap.integral_apply I B,←e.integral_comp_comm IB]
  change (∫ t in Ioi (0:ℝ), e ((shearLogIntegrandLinear (shearLoadedDiagonal lam) t) B)) = _
  have R (t : ℝ) (T : 0<t) :
      e ((shearLogIntegrandLinear (shearLoadedDiagonal lam) t) B)=
        B i j*(((lam i+t)⁻¹*(lam j+t)⁻¹:ℝ):ℂ) := by
    unfold shearLogIntegrandLinear
    rw [shear_log_resolvent_diagonal_read lam t
      (fun i=>(add_pos D T).trans_le (by linarith [H i]))]
    change ((mulLeftRight ℂ _ _ _ B) i j)=_
    rw [shear_log_resolvent_actual_entry,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_inv,
      div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  rw [integral_congr_ae (by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t T
    exact R t T),integral_const_mul,integral_complex_ofReal,
    actual_matrix_log_divided_scalar _ _ (D.trans_le (H i)) (D.trans_le (H j))]

/-- The resolvent integral is the actual spectral logarithm in the
registered positive eigenframe, not just an independently named operator. -/
theorem shear_resolvent_integral_is_spectral_log (lam : ι→ℝ) (δ : ℝ) (D : 0<δ)
    (H : ∀ i,δ≤lam i) :
    shearIntegrableMatrixLog (shearLoadedDiagonal lam) =
      Matrix.diagonal (fun i=>(Real.log (lam i):ℂ)) := by
  ext i j
  let e := (Matrix.entryLinearMap ℂ ℂ i j : @ShearLogMat ι →ₗ[ℂ] ℂ).toContinuousLinearMap
  change e (∫ t in Ioi (0:ℝ),shearLogResolventIntegrand t (shearLoadedDiagonal lam))=_
  rw [←e.integral_comp_comm (base_diag_log_integrable lam δ D H)]
  have R (t : ℝ) (T : 0<t) : e (shearLogResolventIntegrand t (shearLoadedDiagonal lam)) =
      if i=j then (((1+t)⁻¹-(lam i+t)⁻¹:ℝ):ℂ) else 0 := by
    unfold shearLogResolventIntegrand
    rw [shear_log_resolvent_diagonal_read lam t
      (fun k=>(add_pos D T).trans_le (by linarith [H k]))]
    unfold shearDiagonalResolvent e
    change ((((1+t:ℝ)⁻¹:ℂ)•(1: @ShearLogMat ι))-
      Matrix.diagonal (fun k=>((lam k+t:ℝ):ℂ)⁻¹)) i j=_
    by_cases H : i=j
    · subst j
      simp [Complex.ofReal_sub,Complex.ofReal_inv]
    · simp [H]
  rw [integral_congr_ae (by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t T
    exact R t T)]
  by_cases H' : i=j
  · subst j
    simp only [ite_true,Matrix.diagonal_apply_eq]
    rw [integral_complex_ofReal,
      shift_inv_difference_integral 1 (lam i) zero_lt_one (D.trans_le (H i)),Real.log_one,sub_zero]
  · simp [H']

#print axioms shear_resolvent_integral_is_spectral_log
#print axioms actual_matrix_log_divided_scalar
#print axioms actual_integrated_matrix_log_direction_entry
end
end SAQG.Full.Dynamics
