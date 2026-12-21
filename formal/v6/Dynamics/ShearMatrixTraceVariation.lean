import Dynamics.ShearMatrixLogDivided
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! §15.5 arbitrary actual matrix directions at the true diagonal spectral
frame, allowing the eigenvectors to vary along the load directions. The
primitive t↦H(H+tI)⁻¹ produces the exact trace +I term. -/
namespace SAQG.Full.Dynamics
open Matrix ContinuousLinearMap MeasureTheory Set Filter
open scoped Topology Matrix.Norms.L2Operator BigOperators
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shearTraceLog (B : @ShearLogMat ι) : ℂ := Matrix.trace (B*shearIntegrableMatrixLog B)
abbrev shearTraceCLM : @ShearLogMat ι →L[ℂ] ℂ :=
  (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap

private theorem matrix_resolvent_time_deriv (B : @ShearLogMat ι) (t : ℝ)
    (U : IsUnit (B+(t:ℂ)•1)) :
    let R := fun t : ℝ=>Ring.inverse (B+(t:ℂ)•1)
    HasDerivAt R (-(R t*R t)) t := by
  let R := fun t : ℝ=>Ring.inverse (B+(t:ℂ)•1)
  have F : HasDerivAt (fun t : ℝ=>B+t•(1: @ShearLogMat ι)) (1: @ShearLogMat ι) t := by
    simpa only [id_eq,one_smul] using
      (((hasDerivAt_id t).smul_const (1: @ShearLogMat ι)).const_add B)
  have G : HasDerivAt (fun t : ℝ=>B+(t:ℂ)•(1: @ShearLogMat ι)) 1 t := by
    convert F using 1
  obtain ⟨u,hu⟩ := U
  have H : HasFDerivAt Ring.inverse (-mulLeftRight ℂ _ (R t) (R t)) (B+(t:ℂ)•1) := by
    unfold R
    rw [←hu,Ring.inverse_unit]
    exact hasFDerivAt_ringInverse u
  let E : @ShearLogMat ι →L[ℝ] @ShearLogMat ι :=
    (-(mulLeftRight ℂ (@ShearLogMat ι) (R t) (R t))).restrictScalars ℝ
  have HC : HasFDerivAt Ring.inverse E (B+(t:ℂ)•1) := H.restrictScalars ℝ
  have J : HasDerivAt R (E 1) t := by
    exact HasFDerivAt.comp_hasDerivAt t HC G
  have V : E 1=-(R t*R t) := by
    change -(R t*1*R t)=_
    rw [mul_one]
  change HasDerivAt R (-(R t*R t)) t
  rw [←V]
  exact J

private theorem log_trace_resolvent_primitive (lam : ι→ℝ) (δ : ℝ) (D : 0<δ)
    (H : ∀ i,δ≤lam i) (B : @ShearLogMat ι) (V : ‖B-shearLoadedDiagonal lam‖<δ/2) :
    let R := fun t : ℝ=>Ring.inverse (B+(t:ℂ)•1)
    (∫ t in Ioi (0:ℝ),B*(R t*R t))=1 := by
  let R := fun t : ℝ=>Ring.inverse (B+(t:ℂ)•1)
  have G (t : ℝ) (T : 0≤t) := shear_uniform_resolvent_gap_ball lam δ t D T H B V
  have Q (t : ℝ) (T : t∈Ici (0:ℝ)) :
      HasDerivAt (fun t=>B*R t) (-(B*(R t*R t))) t := by
    simpa only [R,mul_neg] using (matrix_resolvent_time_deriv B t (G t T).1).const_mul B
  have J : IntegrableOn (fun t=>B*(R t*R t)) (Ioi 0) := by
    let M := fun t : ℝ=>‖B‖*4*((δ+t)⁻¹)^2
    have CM : ContinuousOn R (Ioi (0:ℝ)) := by
      intro t T
      obtain ⟨u,hu⟩ := (G t T.le).1
      have A : ContinuousAt (fun t : ℝ=>B+(t:ℂ)•(1: @ShearLogMat ι)) t := by fun_prop
      have E : ContinuousAt Ring.inverse (B+(t:ℂ)•1) := hu ▸ NormedRing.inverse_continuousAt u
      exact (ContinuousAt.comp' (f:=fun q : ℝ=>B+(q:ℂ)•(1: @ShearLogMat ι))
        (g:=Ring.inverse) E A).continuousWithinAt
    have I := (shifted_real_inv_sq_integrable δ D).const_mul (‖B‖*4)
    refine I.mono' ((continuousOn_const.mul (CM.mul CM)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t T
    have K := (G t T.le).2
    calc
      _ ≤ ‖B‖*(‖R t‖*‖R t‖) := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖B‖*((2/(δ+t))*(2/(δ+t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul K K (norm_nonneg _) (div_nonneg (by norm_num) (add_pos D T).le)) (norm_nonneg _)
      _ = _ := by ring
  have E : Tendsto (fun t=>B*R t) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have S : Tendsto (fun t : ℝ=>δ+t) atTop atTop := by
      simpa only [id_eq,add_comm δ] using tendsto_atTop_add_const_right atTop δ tendsto_id
    have W := ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop S).const_mul ‖B‖
    simp only [mul_zero] at W
    apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) _ W
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t T
    rw [sub_zero]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (G t T).2 (norm_nonneg _))
  have K := integral_Ioi_of_hasDerivAt_of_tendsto' Q J.neg E
  have Z : B*R 0=1 := by
    have HP : IsUnit B := by simpa using (G 0 le_rfl).1
    simpa [R] using Ring.mul_inverse_cancel B HP
  rw [Z,zero_sub,integral_neg] at K
  exact neg_injective K

theorem actual_trace_log_first_direction_local (lam : ι→ℝ) (δ : ℝ) (D : 0<δ)
    (H : ∀ i,δ≤lam i) (B A : @ShearLogMat ι) (V : ‖B-shearLoadedDiagonal lam‖<δ/2) :
    HasDerivAt (fun t : ℂ=>shearTraceLog (B+t•A))
      (Matrix.trace (A*(shearIntegrableMatrixLog B+1))) 0 := by
  let R := fun t : ℝ=>Ring.inverse (B+(t:ℂ)•1)
  let U := ∫ t in Ioi (0:ℝ),shearLogIntegrandLinear B t
  have RB (t : ℝ) (T : 0≤t) : R t*B=B*R t := by
    have G := (shear_uniform_resolvent_gap_ball lam δ t D T H B V).1
    have L : R t*(B+(t:ℂ)•1)=1 := Ring.inverse_mul_cancel _ G
    have R' : (B+(t:ℂ)•1)*R t=1 := Ring.mul_inverse_cancel _ G
    rw [mul_add,mul_smul_comm,mul_one] at L
    rw [add_mul,smul_mul_assoc,one_mul] at R'
    exact add_right_cancel (L.trans R'.symm)
  have L : HasDerivAt (fun t : ℂ=>B+t•A) A 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℂ)).smul_const A).const_add B)
  have P : HasDerivAt (fun t : ℂ=>shearIntegrableMatrixLog (B+t•A)) (U A) 0 := by
    have J := actual_noncommuting_matrix_log_frechet_local lam δ D H B V
    exact J.comp_hasDerivAt_of_eq (0:ℂ) L (by simp only [zero_smul,add_zero])
  have Q : HasDerivAt (fun t : ℂ=>shearTraceLog (B+t•A))
      (Matrix.trace (A*shearIntegrableMatrixLog B+B*(U A))) 0 := by
    have X := L.mul P
    simp only [zero_smul,add_zero] at X
    exact HasFDerivAt.comp_hasDerivAt (0:ℂ) (shearTraceCLM (ι:=ι)).hasFDerivAt X
  have I := shear_log_frechet_local_integrable lam δ D H B V
  have IA : IntegrableOn (fun t : ℝ=>(shearLogIntegrandLinear B t) A) (Ioi 0) :=
    shear_matrix_clm_evaluation_integrable I A
  have I1 : IntegrableOn (fun t : ℝ=>(shearLogIntegrandLinear B t) (1 : @ShearLogMat ι)) (Ioi 0) :=
    shear_matrix_clm_evaluation_integrable I 1
  let TrB := (shearTraceCLM : @ShearLogMat ι →L[ℂ] ℂ).comp (mulLeftRight ℂ _ B 1)
  let TrA := (shearTraceCLM : @ShearLogMat ι →L[ℂ] ℂ).comp (mulLeftRight ℂ _ 1 A)
  have L' : Matrix.trace (B*(U A))=Matrix.trace A := by
    have J0 := log_trace_resolvent_primitive lam δ D H B V
    have JI : IntegrableOn (fun t=>B*(R t*R t)) (Ioi 0) := by
      have X : (fun t=>B*(R t*R t)) =
          fun t=> (mulLeftRight ℂ _ B 1) ((shearLogIntegrandLinear B t) 1) := by
        funext t
        unfold shearLogIntegrandLinear R
        simp
      rw [X]
      exact ContinuousLinearMap.integrable_comp (σ:=RingHom.id ℂ)
        (φ:=fun t : ℝ=>(shearLogIntegrandLinear B t) (1 : @ShearLogMat ι))
        (μ:=volume.restrict (Ioi (0:ℝ))) (mulLeftRight ℂ (@ShearLogMat ι) B 1) I1
    calc
      _ = ∫ t in Ioi (0:ℝ),TrB ((shearLogIntegrandLinear B t) A) := by
        have EQ : Matrix.trace (B*(U A))=TrB (U A) := by
          simp only [TrB,ContinuousLinearMap.comp_apply,mulLeftRight_apply,mul_one]
          rfl
        rw [EQ]
        unfold U
        rw [ContinuousLinearMap.integral_apply I A,
          ←TrB.integral_comp_comm IA]
      _ = ∫ t in Ioi (0:ℝ),TrA (B*(R t*R t)) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t T
        simp only [TrA,TrB,shearLogIntegrandLinear,ContinuousLinearMap.comp_apply,
          mulLeftRight_apply,mul_one,one_mul]
        change Matrix.trace (B*(R t*A*R t))=Matrix.trace (B*(R t*R t)*A)
        rw [←Matrix.mul_assoc B (R t*A) (R t),
          Matrix.trace_mul_comm (B*(R t*A)) (R t),←Matrix.mul_assoc (R t) B (R t*A),RB t T.le]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [TrA.integral_comp_comm JI,J0]
        simp only [TrA,ContinuousLinearMap.comp_apply,mulLeftRight_apply,one_mul]
        rfl
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.trace_add,←L',←Matrix.trace_add]
  exact Q

/-- Literal mixed trace work in the true squared-mass eigenframe.
A and B need not commute with each other or with the loaded mass operator. -/
theorem actual_mixed_trace_log_divided_difference (lam : ι→ℝ) (δ : ℝ) (D : 0<δ)
    (H : ∀ i,δ≤lam i) (A B : @ShearLogMat ι) :
    let X := shearLoadedDiagonal lam
    let f := fun b : ℂ=>deriv (fun a : ℂ=>shearTraceLog (X+b•B+a•A)) 0
    deriv f 0 =
      ∑ i,∑ j,A i j*B j i*((∫ q in (0:ℝ)..1,(mix q (lam i) (lam j))⁻¹):ℝ) := by
  let X := shearLoadedDiagonal lam
  let f := fun b : ℂ=>deriv (fun a : ℂ=>shearTraceLog (X+b•B+a•A)) 0
  let g := fun b : ℂ=>Matrix.trace (A*(shearIntegrableMatrixLog (X+b•B)+1))
  let U := ∫ t in Ioi (0:ℝ),shearLogIntegrandLinear X t
  have M : ∀ᶠ b : ℂ in 𝓝 0, ‖X+b•B-X‖<δ/2 := by
    have C : Continuous (fun b : ℂ=>‖X+b•B-X‖) := by fun_prop
    exact C.continuousAt (Iio_mem_nhds (by
      change ‖X+(0:ℂ)•B-X‖<δ/2
      rw [zero_smul,add_zero,sub_self,norm_zero]; positivity))
  have E : f=ᶠ[𝓝 0]g := M.mono (fun b h=>
    (actual_trace_log_first_direction_local lam δ D H (X+b•B) A h).deriv)
  have P : HasDerivAt (fun b : ℂ=>X+b•B) B 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℂ)).smul_const B).const_add X)
  have R : HasDerivAt (fun b : ℂ=>shearIntegrableMatrixLog (X+b•B)) (U B) 0 :=
    (actual_noncommuting_matrix_log_frechet lam δ D H).comp_hasDerivAt_of_eq
      (0:ℂ) P (by simp only [X,zero_smul,add_zero])
  have T : HasDerivAt g (Matrix.trace (A*(U B))) 0 := by
    have I := shearTraceCLM.hasFDerivAt.comp_hasDerivAt (0:ℂ) ((R.add_const 1).const_mul A)
    exact I
  change deriv f 0=_
  rw [E.deriv_eq,T.deriv]
  change (∑ i, (A*(U B)) i i)=_
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have C := actual_integrated_matrix_log_direction_entry lam δ D H B j i
  have J : (∫ q in (0:ℝ)..1,(mix q (lam j) (lam i))⁻¹)=
      ∫ q in (0:ℝ)..1,(mix q (lam i) (lam j))⁻¹ := by
    rw [←actual_matrix_log_divided_scalar _ _ (D.trans_le (H j)) (D.trans_le (H i)),
      ←actual_matrix_log_divided_scalar _ _ (D.trans_le (H i)) (D.trans_le (H j))]
    apply integral_congr_ae
    exact .of_forall (fun _=>mul_comm _ _)
  rw [C,J,mul_assoc]

theorem actual_mixed_trace_log_real_weight (lam : ι→ℝ) (δ : ℝ) (D : 0<δ)
    (H : ∀ i,δ≤lam i) (A B : @ShearLogMat ι) :
    let X := shearLoadedDiagonal lam
    let f := fun b : ℂ=>deriv (fun a : ℂ=>shearTraceLog (X+b•B+a•A)) 0
    (deriv f 0).re =
      ∑ i,∑ j,(A i j*B j i).re*(∫ q in (0:ℝ)..1,(mix q (lam i) (lam j))⁻¹) := by
  have E := actual_mixed_trace_log_divided_difference lam δ D H A B
  dsimp only at E ⊢
  rw [E]
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

#print axioms actual_mixed_trace_log_divided_difference
#print axioms actual_mixed_trace_log_real_weight
#print axioms actual_trace_log_first_direction_local
end
end SAQG.Full.Dynamics
