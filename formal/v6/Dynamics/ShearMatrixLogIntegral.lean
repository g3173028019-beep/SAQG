import Dynamics.ShearMatrixLogResolvent
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! §15.5 noncommuting Fréchet derivative of the improper matrix-log
resolvent integral on the actual registered spectral frame. The proof
checks the same open matrix ball for every integration label. -/
namespace SAQG.Full.Dynamics
open Matrix ContinuousLinearMap MeasureTheory Set Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 780000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev ShearLogMat := Matrix ι ι ℂ

def shearIntegrableMatrixLog (B : @ShearLogMat ι) : @ShearLogMat ι :=
  ∫ t in Ioi (0:ℝ),shearLogResolventIntegrand t B

def shearLogIntegrandLinear (B : @ShearLogMat ι) (t : ℝ) :
    @ShearLogMat ι →L[ℂ] @ShearLogMat ι :=
  let V := Ring.inverse (B+(t:ℂ)•1)
  mulLeftRight ℂ _ V V

theorem shifted_real_inv_sq_integrable (d : ℝ) (D : 0<d) :
    IntegrableOn (fun t : ℝ => ((d+t)⁻¹)^2) (Ioi (0:ℝ)) := by
  have E := integrableOn_add_rpow_Ioi_of_lt (a:=(-2:ℝ)) (c:=0) (m:=d) (by norm_num)
    (show -d<0 from neg_lt_zero.2 D)
  refine E.congr_fun (fun t ht=>?_) measurableSet_Ioi
  have P : 0≤t+d := add_nonneg ht.le D.le
  change (t+d)^(-(2:ℝ))=((d+t)⁻¹)^2
  rw [Real.rpow_neg P,Real.rpow_two,inv_pow,add_comm t d]

private theorem actual_log_resolvent_derivative_at_unit {B : @ShearLogMat ι} {t : ℝ}
    (U : IsUnit (B+(t:ℂ)•1)) :
    HasFDerivAt (shearLogResolventIntegrand t) (shearLogIntegrandLinear B t) B := by
  obtain ⟨u,hu⟩ := U
  have D : HasFDerivAt Ring.inverse
      (-mulLeftRight ℂ _ (Ring.inverse (B+(t:ℂ)•1)) (Ring.inverse (B+(t:ℂ)•1))) (B+(t:ℂ)•1) := by
    rw [←hu,Ring.inverse_unit]
    exact hasFDerivAt_ringInverse u
  let c : @ShearLogMat ι := ((1+t:ℝ)⁻¹:ℂ)•1
  let E₀ : @ShearLogMat ι := (t:ℂ)•1
  have Hd : HasFDerivAt (fun y : @ShearLogMat ι=>y+E₀)
      (ContinuousLinearMap.id ℂ (@ShearLogMat ι)) B := (hasFDerivAt_id B).add_const E₀
  have G : HasFDerivAt (fun y : @ShearLogMat ι=>Ring.inverse (y+E₀))
      (-(shearLogIntegrandLinear B t)) B := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id,shearLogIntegrandLinear] using D.comp B Hd
  have Hc : HasFDerivAt (fun _ : @ShearLogMat ι=>c)
      (0 : @ShearLogMat ι →L[ℂ] @ShearLogMat ι) B := hasFDerivAt_const c B
  change HasFDerivAt (fun y : @ShearLogMat ι=>c-Ring.inverse (y+E₀)) (shearLogIntegrandLinear B t) B
  convert Hc.sub G using 1
  rw [zero_sub,neg_neg]

private theorem resolvent_continuous_on_pos (B : @ShearLogMat ι)
    (h : ∀ t : ℝ,0<t→IsUnit (B+(t:ℂ)•1)) :
    ContinuousOn (fun t : ℝ => Ring.inverse (B+(t:ℂ)•1)) (Ioi (0:ℝ)) := by
  intro t T
  obtain ⟨u,hu⟩ := h t T
  have A : ContinuousAt (fun t : ℝ=>B+(t:ℂ)•(1: @ShearLogMat ι)) t := by fun_prop
  apply ContinuousAt.continuousWithinAt
  have K : ContinuousAt Ring.inverse (B+(t:ℂ)•1) := hu ▸ NormedRing.inverse_continuousAt u
  exact ContinuousAt.comp' (f:=fun q : ℝ=>B+(q:ℂ)•(1: @ShearLogMat ι))
    (g:=Ring.inverse) K A

omit [Fintype ι] in
private theorem log_base_resolvent_continuous :
    ContinuousOn (fun t : ℝ=>((1+t:ℝ)⁻¹:ℂ)•(1: @ShearLogMat ι)) (Ioi 0) := by
  have A : Continuous (fun t : ℝ=>1+t) := continuous_const.add continuous_id
  have V : ContinuousOn (fun t : ℝ=>(1+t)⁻¹) (Ioi 0) :=
    A.continuousOn.inv₀ (fun t T=>(add_pos zero_lt_one T).ne')
  have VG : ContinuousOn (fun t : ℝ=>(((1+t)⁻¹:ℝ):ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn V
  have CG : ContinuousOn (fun t : ℝ=>((1+t:ℝ)⁻¹:ℂ)) (Ioi 0) := by
    simpa only [Complex.ofReal_inv] using VG
  exact CG.smul continuousOn_const

theorem shear_log_on_ball_integrable (lam : ι→ℝ) (δ : ℝ) (D : 0<δ)
    (H : ∀ i,δ≤lam i) (B : @ShearLogMat ι) (HB : ‖B-shearLoadedDiagonal lam‖<δ/2) :
    IntegrableOn (fun t => shearLogResolventIntegrand t B) (Ioi (0:ℝ)) := by
  let η := min 1 δ
  have η0 : 0<η := lt_min zero_lt_one D
  have V (t : ℝ) (T : 0≤t) :
      IsUnit (B+(t:ℂ)•1) ∧ ‖Ring.inverse (B+(t:ℂ)•1)‖≤2/(δ+t) :=
    shear_uniform_resolvent_gap_ball lam δ t D T H B HB
  have MC : ContinuousOn (fun t=>shearLogResolventIntegrand t B) (Ioi (0:ℝ)) := by
    unfold shearLogResolventIntegrand
    exact log_base_resolvent_continuous.sub
      (resolvent_continuous_on_pos B (fun t T=>(V t T.le).1))
  have IC := (shifted_real_inv_sq_integrable η η0).const_mul (2*‖B-1‖)
  refine IC.mono' (MC.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t T
  let R := Ring.inverse (B+(t:ℂ)•1)
  have Rt : (B+(t:ℂ)•1)*R=1 := Ring.mul_inverse_cancel _ (V t T.le).1
  have Q : shearLogResolventIntegrand t B=(((1+t:ℝ)⁻¹):ℂ)•((B-1)*R) := by
    have G : (B-1)*R=(B+(t:ℂ)•1)*R-(((1+t:ℝ):ℂ)•1)*R := by
      rw [←sub_mul]
      congr 1
      push_cast
      rw [add_smul,one_smul]
      abel
    rw [G,Rt,smul_mul_assoc,one_mul,shearLogResolventIntegrand,smul_sub,smul_smul]
    have N : ((1+t:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.2 (add_pos zero_lt_one T).ne'
    rw [inv_mul_cancel₀ N,one_smul]
  have I0 : 0<η+t := add_pos_of_pos_of_nonneg η0 T.le
  have L : (1+t)⁻¹≤(η+t)⁻¹ := inv_anti₀ I0 (by unfold η; linarith [min_le_left (1:ℝ) δ])
  have D' : (δ+t)⁻¹≤(η+t)⁻¹ := inv_anti₀ I0 (by unfold η; linarith [min_le_right (1:ℝ) δ])
  have H0 : ‖R‖≤2*(η+t)⁻¹ :=
    (V t T.le).2.trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left D' (by norm_num))
  rw [Q,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (add_pos zero_lt_one T)]
  calc
    _ ≤ (1+t)⁻¹*(‖B-1‖*‖R‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) (inv_nonneg.2 (add_pos zero_lt_one T).le)
    _ ≤ (η+t)⁻¹*(‖B-1‖*(2*(η+t)⁻¹)) :=
      mul_le_mul L (mul_le_mul_of_nonneg_left H0 (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.2 I0.le)
    _ = _ := by ring

theorem base_diag_log_integrable (lam : ι→ℝ) (δ : ℝ) (D : 0<δ) (H : ∀ i,δ≤lam i) :
    IntegrableOn (fun t => shearLogResolventIntegrand t (shearLoadedDiagonal lam)) (Ioi (0:ℝ)) :=
  shear_log_on_ball_integrable lam δ D H _ (by rw [sub_self,norm_zero]; positivity)

theorem actual_noncommuting_matrix_log_frechet_local (lam : ι→ℝ) (δ : ℝ)
    (D : 0<δ) (H : ∀ i,δ≤lam i) (x : @ShearLogMat ι) (HX : ‖x-shearLoadedDiagonal lam‖<δ/2) :
    HasFDerivAt shearIntegrableMatrixLog (∫ t in Ioi (0:ℝ),shearLogIntegrandLinear x t) x := by
  let U := Metric.ball (shearLoadedDiagonal lam) (δ/2)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have UH (B : @ShearLogMat ι) : B∈U ↔ ‖B-shearLoadedDiagonal lam‖<δ/2 := by
    change dist B (shearLoadedDiagonal lam) < δ/2 ↔ _
    rw [dist_eq_norm]
  have hU : x∈U := (UH x).2 HX
  have M : ∀ᶠ B in 𝓝 x, B∈U := Metric.isOpen_ball.mem_nhds hU
  have P (B : @ShearLogMat ι) (HB : B∈U) (t : ℝ) (T : 0<t) :=
    shear_uniform_resolvent_gap_ball lam δ t D T.le H B ((UH B).1 HB)
  have L (B : @ShearLogMat ι) (HB : B∈U) :
      ContinuousOn (fun t : ℝ=>Ring.inverse (B+(t:ℂ)•1)) (Ioi (0:ℝ)) :=
    resolvent_continuous_on_pos B (fun t T=>(P B HB t T).1)
  have C (B : @ShearLogMat ι) (HB : B∈U) :
      ContinuousOn (fun t=>shearLogResolventIntegrand t B) (Ioi (0:ℝ)) := by
    unfold shearLogResolventIntegrand
    exact log_base_resolvent_continuous.sub (L B HB)
  have CL : ContinuousOn (shearLogIntegrandLinear x) (Ioi (0:ℝ)) := by
    unfold shearLogIntegrandLinear
    have L' := L x hU
    exact ((mulLeftRight ℂ (@ShearLogMat ι)).continuous.continuousOn.comp L' (mapsTo_univ _ _)).clm_apply L'
  have IB : Integrable (fun t : ℝ=>4*((δ+t)⁻¹)^2) μ :=
    (shifted_real_inv_sq_integrable δ D).const_mul 4
  change HasFDerivAt (fun B=>∫ t,shearLogResolventIntegrand t B ∂μ)
    (∫ t,shearLogIntegrandLinear x t ∂μ) x
  have DB : ∀ᵐ t ∂μ,∀ B∈U,HasFDerivAt (shearLogResolventIntegrand t) (shearLogIntegrandLinear B t) B := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t T
    intro B HB
    exact actual_log_resolvent_derivative_at_unit (P B HB t T).1
  have NB : ∀ᵐ t ∂μ,∀ B∈U,‖shearLogIntegrandLinear B t‖≤4*((δ+t)⁻¹)^2 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t T
    intro B HB
    let R := Ring.inverse (B+(t:ℂ)•1)
    have E := (P B HB t T).2
    change ‖mulLeftRight ℂ _ R R‖≤_
    calc
      _ ≤ ‖R‖*‖R‖ := opNorm_mulLeftRight_apply_apply_le ℂ (@ShearLogMat ι) R R
      _ ≤ (2/(δ+t))*(2/(δ+t)) := mul_le_mul E E (norm_nonneg _) (div_nonneg (by norm_num) (add_pos D T).le)
      _ = _ := by ring
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=U) (bound:=fun t=>4*((δ+t)⁻¹)^2) M
    (M.mono (fun B HB=>(C B HB).aestronglyMeasurable measurableSet_Ioi))
    (shear_log_on_ball_integrable lam δ D H x HX)
    (CL.aestronglyMeasurable measurableSet_Ioi) NB IB DB

theorem actual_noncommuting_matrix_log_frechet (lam : ι→ℝ) (δ : ℝ)
    (D : 0<δ) (H : ∀ i,δ≤lam i) :
    let B := shearLoadedDiagonal lam
    HasFDerivAt shearIntegrableMatrixLog (∫ t in Ioi (0:ℝ),shearLogIntegrandLinear B t) B :=
  actual_noncommuting_matrix_log_frechet_local lam δ D H _ (by rw [sub_self,norm_zero]; positivity)

theorem shear_log_frechet_local_integrable (lam : ι→ℝ) (δ : ℝ)
    (D : 0<δ) (H : ∀ i,δ≤lam i) (B : @ShearLogMat ι) (HB : ‖B-shearLoadedDiagonal lam‖<δ/2) :
    IntegrableOn (shearLogIntegrandLinear B) (Ioi (0:ℝ)) := by
  have G (t : ℝ) (T : 0≤t) :=
    shear_uniform_resolvent_gap_ball lam δ t D T H B HB
  have L := resolvent_continuous_on_pos B (fun t T => (G t T.le).1)
  have CL : ContinuousOn (shearLogIntegrandLinear B) (Ioi (0:ℝ)) := by
    unfold shearLogIntegrandLinear
    exact ((mulLeftRight ℂ (@ShearLogMat ι)).continuous.continuousOn.comp L (mapsTo_univ _ _)).clm_apply L
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have I : Integrable (fun t : ℝ=>4*((δ+t)⁻¹)^2) μ :=
    (shifted_real_inv_sq_integrable δ D).const_mul 4
  have M : AEStronglyMeasurable (shearLogIntegrandLinear B) μ :=
    CL.aestronglyMeasurable measurableSet_Ioi
  exact I.mono' M (by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t T
    let V := Ring.inverse (B+(t:ℂ)•1)
    have A := (G t T.le).2
    change ‖mulLeftRight ℂ _ V V‖≤_
    calc
      _ ≤ ‖V‖*‖V‖ := opNorm_mulLeftRight_apply_apply_le ℂ (@ShearLogMat ι) V V
      _ ≤ (2/(δ+t))*(2/(δ+t)) := mul_le_mul A A (norm_nonneg _) (div_nonneg (by norm_num) (add_pos D T).le)
      _ = _ := by ring)

theorem shear_log_frechet_base_integrable (lam : ι→ℝ) (δ : ℝ)
    (D : 0<δ) (H : ∀ i,δ≤lam i) :
    IntegrableOn (shearLogIntegrandLinear (shearLoadedDiagonal lam)) (Ioi (0:ℝ)) :=
  shear_log_frechet_local_integrable lam δ D H _ (by rw [sub_self,norm_zero]; positivity)

#print axioms actual_noncommuting_matrix_log_frechet
end
end SAQG.Full.Dynamics
