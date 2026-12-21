import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact continuous-time memory from the actual retained modal
trajectory of a constant block generator. This is distinct from
spatial finite-speed claims about the discrete causal flight model. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open ContinuousLinearMap NormedSpace MeasureTheory
namespace SAQG.Quantum.Section02

variable {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C]

def continuousCollarFlow (D : C→L[ℂ]C) (t : ℝ) : C→L[ℂ]C :=
  exp (t • D)

theorem continuous_collar_flow_add (D : C→L[ℂ]C) (t s : ℝ) :
    continuousCollarFlow D (t+s)=continuousCollarFlow D t*continuousCollarFlow D s := by
  let +nondep : NormedAlgebra ℚ (C→L[ℂ]C) := .restrictScalars ℚ ℂ _
  unfold continuousCollarFlow
  rw [add_smul,exp_add_of_commute]
  exact ((Commute.refl D).smul_left t).smul_right s

omit [CompleteSpace C] in
@[simp] theorem continuous_collar_flow_zero (D : C→L[ℂ]C) :
    continuousCollarFlow D 0=1 := by
  simp [continuousCollarFlow]

theorem continuous_collar_flow_derivative (D : C→L[ℂ]C) (t : ℝ) :
    HasDerivAt (continuousCollarFlow D) (continuousCollarFlow D t*D) t :=
  hasDerivAt_exp_smul_const (𝕂:=ℝ) D t

theorem continuous_collar_flow_continuous (D : C→L[ℂ]C) :
    Continuous (continuousCollarFlow D) :=
  continuous_iff_continuousAt.2 fun t=>(continuous_collar_flow_derivative D t).continuousAt

omit [CompleteSpace C] in
private theorem complex_linear_apply_real_derivative
    {U : ℝ → C→L[ℂ]C} {V : C→L[ℂ]C} {y : ℝ→C} {v : C} {s : ℝ}
    (hU : HasDerivAt U V s) (hy : HasDerivAt y v s) :
    HasDerivAt (fun t=>U t (y t)) (V (y s)+U s v) s := by
  let R := (ContinuousLinearMap.restrictScalarsIsometry ℂ C C ℝ ℝ).toContinuousLinearMap
  have hR := R.hasFDerivAt.comp_hasDerivAt s hU
  exact hR.clm_apply hy

theorem original_continuous_collar_variation_of_constants (D : C→L[ℂ]C)
    (f y : ℝ→C) (hf : Continuous f)
    (hY : ∀ s, HasDerivAt y (D (y s)+f s) s) (t : ℝ) :
    y t=continuousCollarFlow D t (y 0)+∫ s in 0..t,continuousCollarFlow D (t-s) (f s) := by
  let V := continuousCollarFlow D
  let j (s : ℝ) := V (-s) (f s)
  have hj : Continuous j :=
    ((continuous_collar_flow_continuous D).comp continuous_neg).clm_apply hf
  have hFactor (s : ℝ) : HasDerivAt (fun τ=> V (-τ) (y τ)) (j s) s := by
    have hback : HasDerivAt (fun τ=> V (-τ)) (-(V (-s)*D)) s := by
      have hneg : HasDerivAt (fun τ : ℝ=> -τ) (-1) s := (hasDerivAt_id s).neg
      simpa only [Function.comp_def,neg_smul,one_smul] using
        (continuous_collar_flow_derivative D (-s)).scomp s hneg
    have d := complex_linear_apply_real_derivative hback (hY s)
    have hz : (-(V (-s)*D)) (y s)+V (-s) (D (y s)+f s)=j s := by
      rw [neg_apply,mul_apply_eq_comp,map_add]
      unfold j
      abel
    rw [hz] at d
    exact d
  have hjI : IntervalIntegrable j volume 0 t := hj.intervalIntegrable _ _
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>hFactor s) hjI
  change (∫ s in 0..t,j s)=V (-t) (y t)-V (-0) (y 0) at hI
  have hV0 : V 0=1 := continuous_collar_flow_zero D
  rw [neg_zero,hV0] at hI
  change (∫ s in 0..t,j s)=V (-t) (y t)-y 0 at hI
  have hMain : V (-t) (y t)=y 0+∫ s in 0..t,j s := by rw [hI]; abel
  have hUnit : V t (V (-t) (y t))=y t := by
    have hV : V t*V (-t)=1 := by
      change continuousCollarFlow D t*continuousCollarFlow D (-t)=1
      rw [←continuous_collar_flow_add,add_neg_cancel,continuous_collar_flow_zero]
    rw [←mul_apply_eq_comp,hV]
    rfl
  rw [hMain,map_add,←(V t).intervalIntegral_comp_comm hjI] at hUnit
  refine hUnit.symm.trans ?_
  unfold j
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  change V t (V (-s) (f s))=V (t-s) (f s)
  have hV : V t*V (-s)=V (t-s) := by
    change continuousCollarFlow D t*continuousCollarFlow D (-s)=continuousCollarFlow D (t-s)
    rw [←continuous_collar_flow_add,sub_eq_add_neg]
  rw [←mul_apply_eq_comp,hV]

def actualContinuousCollarGenerator (A : E→L[ℂ]E) (B : C→L[ℂ]E)
    (L : E→L[ℂ]C) (D : C→L[ℂ]C) : E×C→L[ℂ]E×C :=
  ((A.comp (fst ℂ E C))+(B.comp (snd ℂ E C))).prod
    ((D.comp (snd ℂ E C))+(L.comp (fst ℂ E C)))

def actualContinuousCollarPath (A : E→L[ℂ]E) (B : C→L[ℂ]E)
    (L : E→L[ℂ]C) (D : C→L[ℂ]C) (p : E×C) (t : ℝ) : E×C :=
  continuousCollarFlow (actualContinuousCollarGenerator A B L D) t p

theorem actual_continuous_collar_joint_derivative (A : E→L[ℂ]E) (B : C→L[ℂ]E)
    (L : E→L[ℂ]C) (D : C→L[ℂ]C) (p : E×C) (t : ℝ) :
    let ψ := actualContinuousCollarPath A B L D p
    HasDerivAt ψ (A (ψ t).1+B (ψ t).2,D (ψ t).2+L (ψ t).1) t := by
  dsimp only
  let G := actualContinuousCollarGenerator A B L D
  have hG : HasDerivAt (continuousCollarFlow G) (G*continuousCollarFlow G t) t :=
    hasDerivAt_exp_smul_const' (𝕂:=ℝ) G t
  have h := complex_linear_apply_real_derivative hG (hasDerivAt_const t p)
  change HasDerivAt (fun s=>continuousCollarFlow G s p) (G (continuousCollarFlow G t p)) t
  simpa only [mul_apply_eq_comp,map_zero,add_zero] using h

theorem original_actual_continuous_eliminated_memory (A : E→L[ℂ]E) (B : C→L[ℂ]E)
    (L : E→L[ℂ]C) (D : C→L[ℂ]C) (p : E×C) (t : ℝ) :
    let ψ := actualContinuousCollarPath A B L D p
    HasDerivAt (fun s=>(ψ s).1)
      (A (ψ t).1+B (continuousCollarFlow D t p.2)+
        ∫ s in 0..t,B (continuousCollarFlow D (t-s) (L (ψ s).1))) t := by
  dsimp only
  let ψ := actualContinuousCollarPath A B L D p
  have h (s : ℝ) : HasDerivAt ψ (A (ψ s).1+B (ψ s).2,D (ψ s).2+L (ψ s).1) s :=
    actual_continuous_collar_joint_derivative A B L D p s
  have hCont : Continuous ψ := continuous_iff_continuousAt.2 fun s=>(h s).continuousAt
  have hF : Continuous (fun s=>L (ψ s).1) := L.continuous.comp hCont.fst
  have hY (s : ℝ) : HasDerivAt (fun τ=>(ψ τ).2) (D (ψ s).2+L (ψ s).1) s := (h s).snd
  have hYEq := original_continuous_collar_variation_of_constants D _ _ hF hY t
  have h0 : ψ 0=p := by
    change continuousCollarFlow (actualContinuousCollarGenerator A B L D) 0 p=_
    rw [continuous_collar_flow_zero]
    rfl
  rw [h0] at hYEq
  have hI : IntervalIntegrable (fun s=>continuousCollarFlow D (t-s) (L (ψ s).1)) volume 0 t :=
    (((continuous_collar_flow_continuous D).comp (continuous_const.sub continuous_id)).clm_apply
      hF).intervalIntegrable _ _
  have hX : HasDerivAt (fun s=>(ψ s).1) (A (ψ t).1+B (ψ t).2) t := (h t).fst
  rw [hYEq,map_add,←B.intervalIntegral_comp_comm hI,←add_assoc] at hX
  exact hX

#print axioms original_continuous_collar_variation_of_constants
#print axioms actual_continuous_collar_joint_derivative
#print axioms original_actual_continuous_eliminated_memory
end SAQG.Quantum.Section02
