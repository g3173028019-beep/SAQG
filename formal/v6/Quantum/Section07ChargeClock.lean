import Quantum.MatrixClock
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The actual P=-i∂ on the rapidity test domain and the finite
noncommuting clock's exact integrated return. The clock contact is
the actual second-order Taylor coefficient, not an added source. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open scoped BigOperators Matrix Topology FourierTransform
open Filter MeasureTheory Matrix Complex
namespace SAQG.Quantum.Section07
open MatrixClock

theorem original_rapidity_charge_fourier {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℝ→E) (hf : Integrable f) (hD : Differentiable ℝ f) (hDf : Integrable (deriv f)) :
    𝓕 ((-Complex.I) • deriv f) = fun k : ℝ => ((2*Real.pi*k:ℝ):ℂ) • (𝓕 f k) := by
  ext k : 1
  have hSmul : 𝓕 ((-Complex.I) • deriv f) k = (-Complex.I) • 𝓕 (deriv f) k := by
    rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul (deriv f),
      ←integral_smul]
    congr 1
    funext z
    rw [Pi.smul_apply]
    exact smul_comm _ _ _
  rw [hSmul,Real.fourier_deriv hf hD hDf,smul_smul]
  congr 1
  push_cast
  linear_combination -(2*(Real.pi:ℂ)*(k:ℂ))*Complex.I_mul_I

theorem original_rail_actual_quadratic_contact (I ν : ℝ) (hI : 0<I) (hν : 0<ν) :
    Tendsto (fun D : ℝ => railCost I ν D/D^2) (𝓝[≠] 0) (𝓝 (1/(2*I))) := by
  let S (D : ℝ) := Real.sqrt (1+D^2/(I^2*ν^2))
  have hS : Continuous S := by fun_prop
  have hS0 : S 0=1 := by simp [S]
  have h : Tendsto (fun D=>(1:ℝ)/(I*(S D+1))) (𝓝[≠] 0) (𝓝 (1/(I*(S 0+1)))) :=
    (tendsto_const_nhds.div (tendsto_const_nhds.mul
      (((hS.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds))
      (by rw [hS0]; positivity))
  rw [hS0] at h
  have h' : 1/(I*((1:ℝ)+1))=1/(2*I) := by ring
  rw [h'] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with D hD
  have hne : D≠0 := by simpa using hD
  have hs : (S D)^2=1+D^2/(I^2*ν^2) := Real.sq_sqrt (by positivity)
  have hs1 : 0<S D+1 := by unfold S; positivity
  have hDen : I*(S D+1)≠0 := (mul_pos hI hs1).ne'
  change 1/(I*(S D+1))=I*ν^2*(S D-1)/D^2
  apply (div_eq_div_iff hDen (pow_ne_zero _ hne)).2
  have hEq : D^2=I^2*ν^2*((S D)^2-1) := by
    rw [hs]; field_simp [hI.ne',hν.ne']; ring
  rw [hEq]
  ring

section Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def actualIntegratedMatrixReturn (C : ClockSpec ι) (P t θ : ℝ) : Matrix ι ι ℂ :=
  Complex.exp (Complex.I * ((P*θ:ℝ):ℂ)) • phase (C.energy 0) t P

theorem original_actual_integrated_return_constant (C : ClockSpec ι) (P t ω : ℝ) :
    actualIntegratedMatrixReturn C P t (t*ω)=phase (C.energy ω) t P := by
  rw [C.selected_charge_phase,actualIntegratedMatrixReturn,mul_assoc]

theorem original_actual_integrated_return_composition (C : ClockSpec ι) (P t s a b : ℝ) :
    actualIntegratedMatrixReturn C P (t+s) (a+b)=
      actualIntegratedMatrixReturn C P t a*actualIntegratedMatrixReturn C P s b := by
  rw [actualIntegratedMatrixReturn,actualIntegratedMatrixReturn,actualIntegratedMatrixReturn,
    phase_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←Complex.exp_add]
  congr 2
  push_cast
  ring

open scoped Matrix.Norms.Operator in
theorem original_actual_integrated_return_dynamics (C : ClockSpec ι) (P t : ℝ)
    (θ : ℝ→ℝ) (ω : ℝ) (hθ : HasDerivAt θ ω t) :
    HasDerivAt (fun u=>actualIntegratedMatrixReturn C P u (θ u))
      (((-Complex.I) • C.energy ω P)*actualIntegratedMatrixReturn C P t (θ t)) t := by
  let A := (-Complex.I) • C.energy 0 P
  let b : ℂ := Complex.I*(P:ℂ)
  let f (u : ℝ) := Complex.exp (b*(θ u:ℂ))
  have hθc : HasDerivAt (fun u=>(θ u:ℂ)) (ω:ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hθ
  have hc := (hθc.const_mul b).cexp
  have hf : HasDerivAt f (Complex.exp (b*(θ t:ℂ))*(b*(ω:ℂ))) t := hc
  have hp : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A))
      (A*NormedSpace.exp (t • A)) t := hasDerivAt_exp_smul_const' (𝕂:=ℝ) A t
  have h := hf.smul hp
  have hpPhase (u : ℝ) : NormedSpace.exp (u • A)=phase (C.energy 0) u P := by
    change NormedSpace.exp (((u:ℂ)) • ((-Complex.I) • C.energy 0 P))=_
    rw [smul_smul,mul_comm,phase]
  have hF (u : ℝ) : f u • NormedSpace.exp (u • A) =
      actualIntegratedMatrixReturn C P u (θ u) := by
    rw [hpPhase,actualIntegratedMatrixReturn]
    unfold f b
    push_cast
    rw [mul_assoc]
  have hDeriv : f t • (A*NormedSpace.exp (t • A))+
      (Complex.exp (b*(θ t:ℂ))*(b*(ω:ℂ))) • NormedSpace.exp (t • A) =
      ((-Complex.I) • C.energy ω P)*actualIntegratedMatrixReturn C P t (θ t) := by
    rw [←hF]
    have he : (-Complex.I) • C.energy ω P = A+(b*(ω:ℂ)) • (1 : Matrix ι ι ℂ) := by
      have heSrc : C.energy ω P = C.energy 0 P - ((P*ω:ℝ):ℂ) • 1 := by
        simp only [ClockSpec.energy,mul_zero,sub_zero,Complex.ofReal_sub,sub_smul]
        abel
      have hb1 : (-Complex.I)*((P*ω:ℝ):ℂ)=-(b*(ω:ℂ)) := by
        unfold b
        push_cast
        ring
      change (-Complex.I) • C.energy ω P = (-Complex.I) • C.energy 0 P+_
      rw [heSrc,smul_sub,smul_smul,hb1]
      simp only [neg_smul,sub_neg_eq_add]
    simp only [he,add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,smul_smul]
    rfl
  rw [hDeriv] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u=>(hF u).symm)

end Matrix

#print axioms original_rapidity_charge_fourier
#print axioms original_rail_actual_quadratic_contact
#print axioms original_actual_integrated_return_constant
#print axioms original_actual_integrated_return_composition
#print axioms original_actual_integrated_return_dynamics
end SAQG.Quantum.Section07
