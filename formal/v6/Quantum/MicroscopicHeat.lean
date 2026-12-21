import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Quantum.OriginalDeterminant
import Dynamics.Analytic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The actual noncommuting microscopic support, org:mass and org:det.
The trace counts all eight Clifford components before per-copy division. -/
open Matrix Filter MeasureTheory Set
open scoped BigOperators Matrix Kronecker Topology
noncomputable section
set_option maxHeartbeats 950000
namespace SAQG.Quantum.MicroscopicHeat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def contactP (e : ι → ℝ) : Matrix ι ι ℝ := vecMulVec e e

def supportComm (H : Matrix ι ι ℝ) (e : ι → ℝ) : Matrix ι ι ℝ :=
  H*contactP e-contactP e*H

def supportLinear (H : Matrix ι ι ℝ) (e : ι → ℝ) : ℝ :=
  2*(H^2*contactP e).trace-((supportComm H e)^2).trace

private theorem trace_one_copy : (1 : Matrix Copy Copy ℝ).trace = 8 := by
  simp [Copy,Half,Matrix.trace_one]

omit [DecidableEq ι] in
theorem trace_contactP (e : ι → ℝ) (he : ∑ i, e i^2=1) : (contactP e).trace = 1 := by
  simpa [contactP,Matrix.trace,Matrix.diag,Matrix.vecMulVec_apply,pow_two] using he

theorem trace_contactP_sq (e : ι → ℝ) (he : ∑ i, e i^2=1) :
    (contactP e ^ 2).trace = 1 := by
  rw [contactP,rankOne_projector e he,← contactP,trace_contactP e he]

theorem odd_clifford_trace (x a b : ℝ) : (G0*Gr x a b).trace = 0 := by
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_eq_zero
  intro i _
  rw [G0,Matrix.diagonal_mul]
  cases i <;> simp [Gr]

theorem odd_clifford_square (x a b : ℝ) :
    (G0*Gr x a b)^2 = -(signedNormSq x a b • (1 : Matrix Copy Copy ℝ)) := by
  have h : Gr x a b*G0 = -(G0*Gr x a b) := by
    rw [G0_Gr_anticommute,neg_neg]
  rw [pow_two,show G0*Gr x a b*(G0*Gr x a b) =
      G0*(Gr x a b*G0)*Gr x a b by simp only [Matrix.mul_assoc]]
  rw [h,Matrix.mul_neg,Matrix.neg_mul]
  congr 1
  rw [show G0*(G0*Gr x a b)*Gr x a b = G0^2*(Gr x a b)^2 by
    simp only [pow_two,Matrix.mul_assoc],G0_sq,Gr_sq,Matrix.one_mul]

theorem tensorMass_trace_sq (H : Matrix ι ι ℝ) (e : ι → ℝ) (he : ∑ i, e i^2=1)
    (x a b : ℝ) :
    (tensorMass H e x a b ^ 2).trace = 8*((H^2).trace+signedNormSq x a b) := by
  rw [tensorMass_square H e he]
  simp only [Matrix.trace_add,Matrix.trace_kronecker,trace_one_copy,odd_clifford_trace,mul_zero,
    add_zero,Matrix.trace_smul]
  rw [← contactP,trace_contactP e he]
  ring

private theorem support_diag_trace_sq (H : Matrix ι ι ℝ) (e : ι → ℝ)
    (he : ∑ i, e i^2=1) (s : ℝ) :
    ((H^2+s • contactP e)^2).trace =
      (H^4).trace + 2*s*(H^2*contactP e).trace+s^2 := by
  rw [pow_two,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  simp only [Matrix.trace_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  rw [Matrix.trace_mul_comm (contactP e) (H^2),← pow_two (contactP e),
    trace_contactP_sq e he,← pow_two (H^2),← pow_mul H 2 2]
  ring

/-- Exact fourth-mass trace including the noncommuting contact term.
Only its coefficient linear in the squared load sees the commutator. -/
theorem tensorMass_trace_fourth (H : Matrix ι ι ℝ) (e : ι → ℝ) (he : ∑ i, e i^2=1)
    (x a b : ℝ) :
    let s := signedNormSq x a b
    (tensorMass H e x a b ^ 4).trace = 8*((H^4).trace + s*supportLinear H e+s^2) := by
  let s := signedNormSq x a b
  let A := H^2+s • contactP e
  let K := supportComm H e
  let C := G0*Gr x a b
  change (tensorMass H e x a b ^ 4).trace = 8*((H^4).trace + s*supportLinear H e+s^2)
  have h : tensorMass H e x a b ^ 2 = A ⊗ₖ (1 : Matrix Copy Copy ℝ)+K ⊗ₖ C :=
    tensorMass_square H e he x a b
  have hp : tensorMass H e x a b ^ 4 = (tensorMass H e x a b ^ 2)^2 := by
    rw [← pow_mul]
  rw [hp,h,pow_two,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  simp only [Matrix.trace_add, ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    Matrix.trace_kronecker,trace_one_copy]
  have hC : C.trace = 0 := odd_clifford_trace x a b
  have hCC : (C*C).trace = -s*8 := by
    rw [← pow_two]
    change ((G0*Gr x a b)^2).trace = _
    rw [odd_clifford_square,Matrix.trace_neg,Matrix.trace_smul,trace_one_copy]
    change -(s*8) = -s*8
    ring
  rw [hC,hCC,← pow_two A]
  have hA : (A^2).trace = (H^4).trace+2*s*(H^2*contactP e).trace+s^2 :=
    support_diag_trace_sq H e he s
  rw [hA]
  unfold supportLinear
  rw [pow_two (supportComm H e)]
  ring

/-- 0−A−B+AB, the heat sign in the manuscript. -/
def fourArm (f : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ := f 0 0-f a 0-f 0 b+f a b

def squaredLoadTrace (H : Matrix ι ι ℝ) (e : ι → ℝ) (power : ℕ) (x a b : ℝ) : ℝ :=
  (tensorMass H e (Real.sqrt x) (Real.sqrt a) (Real.sqrt b) ^ power).trace

theorem fourArm_trace_sq_zero (H : Matrix ι ι ℝ) (e : ι → ℝ) (he : ∑ i, e i^2=1)
    (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fourArm (squaredLoadTrace H e 2 x) a b = 0 := by
  unfold fourArm squaredLoadTrace
  simp only [tensorMass_trace_sq H e he,signedNormSq,Real.sqrt_zero,zero_pow (by decide : 2 ≠ 0),
    Real.sq_sqrt hx,Real.sq_sqrt ha,Real.sq_sqrt hb]
  ring

theorem fourArm_trace_fourth (H : Matrix ι ι ℝ) (e : ι → ℝ) (he : ∑ i, e i^2=1)
    (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fourArm (squaredLoadTrace H e 4 x) a b = 16*a*b := by
  unfold fourArm squaredLoadTrace
  simp only [tensorMass_trace_fourth H e he,signedNormSq,Real.sqrt_zero,zero_pow (by decide : 2 ≠ 0),
    Real.sq_sqrt hx,Real.sq_sqrt ha,Real.sq_sqrt hb]
  ring

#print axioms tensorMass_trace_fourth
#print axioms fourArm_trace_sq_zero
#print axioms fourArm_trace_fourth

omit [DecidableEq ι] in
theorem port_scaled_atTop (s : SpectralPort ι) :
    Tendsto (fun l : ℝ => l*s.T l) atTop (𝓝 1) := by
  have hv : ∀ i : ι, Tendsto
      (fun l : ℝ => s.w i*(1+s.mass i^2*l⁻¹)⁻¹) atTop (𝓝 (s.w i)) := by
    intro i
    have hc : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hc.add ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (s.mass i^2))
    have h' : Tendsto (fun l : ℝ => 1+s.mass i^2*l⁻¹) atTop (𝓝 1) := by
      simpa only [mul_zero,add_zero] using h
    simpa using (h'.inv₀ one_ne_zero).const_mul (s.w i)
  have hs := tendsto_finsetSum Finset.univ (fun i _ => hv i)
  rw [s.w_unit] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  rw [s.exact_positive_decomposition l hl.le,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hD : l+s.mass i^2 ≠ 0 := by positivity
  have hD' : 1+s.mass i^2*l⁻¹ ≠ 0 := by positivity
  field_simp [hl.ne',hD,hD']

omit [DecidableEq ι] in
theorem port_decay_atTop (s : SpectralPort ι) : Tendsto s.T atTop (𝓝 0) := by
  have h := (port_scaled_atTop s).mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  field_simp [hl.ne']

def mixedLog (s : SpectralPort ι) (x a b l : ℝ) : ℝ := Real.log (mixedRatio (s.T l) x a b)

omit [DecidableEq ι] in
/-- Exact large-frequency coefficient of the log per Clifford component.
The exposure need not be nonzero, so use a squeeze rather than divide
by a possibly vanishing load. -/
theorem mixedLog_tail (s : SpectralPort ι) (x a b : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun l : ℝ => l^2*mixedLog s x a b l) atTop (𝓝 (a*b)) := by
  let den := fun l : ℝ => (1+x*s.T l)*(1+(x+a+b)*s.T l)
  let u := fun l : ℝ => a*b*s.T l^2/den l
  have hT := port_decay_atTop s
  have hD : Tendsto den atTop (𝓝 1) := by
    have h1 : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [den,mul_zero,add_zero,mul_one] using (h1.add (hT.const_mul x)).mul
      (h1.add (hT.const_mul (x+a+b)))
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := ((hT.pow 2).const_mul (a*b)).div hD one_ne_zero
    change Tendsto (fun l : ℝ => a*b*s.T l^2/den l) atTop _ at h
    simpa only [u,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div] using h
  have hL : Tendsto (fun l : ℝ => l^2*u l) atTop (𝓝 (a*b)) := by
    have h := (((port_scaled_atTop s).pow 2).const_mul (a*b)).div hD one_ne_zero
    have H : (fun l : ℝ => a*b*(l*s.T l)^2/den l) = (fun l : ℝ => l^2*u l) := by
      funext l
      unfold u
      ring
    change Tendsto (fun l : ℝ => a*b*(l*s.T l)^2/den l) atTop _ at h
    simpa only [H,one_pow,mul_one,div_one] using h
  have hLow : Tendsto (fun l : ℝ => 2*(l^2*u l)/(u l+2)) atTop (𝓝 (a*b)) := by
    have h := (hL.const_mul 2).div (hu.add_const 2) (by norm_num)
    have hS : 2*(a*b)/(0+2) = a*b := by ring
    change Tendsto (fun l : ℝ => 2*(l^2*u l)/(u l+2)) atTop _ at h
    simpa only [hS] using h
  have hg : ∀ᶠ l : ℝ in atTop,
      2*(l^2*u l)/(u l+2) ≤ l^2*mixedLog s x a b l ∧
      l^2*mixedLog s x a b l ≤ l^2*u l := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with l hl
    have ht : 0 ≤ s.T l := by
      rw [s.exact_positive_decomposition l hl]
      exact Finset.sum_nonneg (fun i _ => div_nonneg (s.w_nonneg i) (by positivity))
    have hU : 0 ≤ u l := by unfold u den; positivity
    rw [mixedLog,mixedRatio_identity _ _ _ _ ht hx ha hb]
    change 2*(l^2*u l)/(u l+2) ≤ l^2*Real.log (1+u l) ∧
      l^2*Real.log (1+u l) ≤ l^2*u l
    constructor
    · calc
        _ = l^2*(2*u l/(u l+2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg hU) (sq_nonneg l)
    · exact mul_le_mul_of_nonneg_left (Real.log_one_add_le_self (by linarith)) (sq_nonneg l)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hL
    (hg.mono (fun _ h => h.1)) (hg.mono (fun _ h => h.2))

def realLoadedDet (H : Matrix ι ι ℝ) (e : ι → ℝ) (x a b l : ℝ) : ℝ :=
  (tensorMass H e (Real.sqrt x) (Real.sqrt a) (Real.sqrt b)^2+l • 1).det

def realMixedRelativeLog (H : Matrix ι ι ℝ) (e : ι → ℝ) (x a b l : ℝ) : ℝ :=
  Real.log ((realLoadedDet H e x a 0 l*realLoadedDet H e x 0 b l) /
    (realLoadedDet H e x 0 0 l*realLoadedDet H e x a b l))

private theorem realFreeDet_ne (H : Matrix ι ι ℝ) (hH : H.PosDef) (e : ι → ℝ)
    (he : ∑ i, e i^2=1) (l : ℝ) (hl : 0 ≤ l) :
    (tensorMass H e 0 0 0 ^ 2+l • 1).det ≠ 0 := by
  rw [original_frame_shifted_square_det H hH e he,massAt_zero_load]
  let s := SpectralPort.fromSupport H hH e he
  have h : (freeAt s.mass 0 ^ 2+l • 1) =
      diagonal (fun z : ι×Copy => s.mass z.1^2+l) := by
    rw [freeAt,pow_two,Matrix.diagonal_mul_diagonal]
    ext ⟨i,c⟩ ⟨j,d⟩
    by_cases h : (i,c) = (j,d)
    · cases h
      cases c <;> simp [grading,pow_two]
    · simp [h]
  change (freeAt s.mass 0 ^ 2+l • 1).det ≠ 0
  rw [h,Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro z _
  have hp := s.positive z.1
  positivity

private theorem realLoadedDet_factor (H : Matrix ι ι ℝ) (hH : H.PosDef) (e : ι → ℝ)
    (he : ∑ i, e i^2=1) (x a b l : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 ≤ l) :
    let s := SpectralPort.fromSupport H hH e he
    realLoadedDet H e x a b l =
      (tensorMass H e 0 0 0 ^ 2+l • 1).det*(1+(x+a+b)*s.T l)^8 := by
  unfold realLoadedDet
  rw [original_frame_real_determinant H hH e he _ _ _ _ hl]
  simp only [signedNormSq,Real.sq_sqrt hx,Real.sq_sqrt ha,Real.sq_sqrt hb]

theorem realMixedRelativeLog_bridge (H : Matrix ι ι ℝ) (hH : H.PosDef) (e : ι → ℝ)
    (he : ∑ i, e i^2=1) (x a b l : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 ≤ l) :
    realMixedRelativeLog H e x a b l = 8*mixedLog (SpectralPort.fromSupport H hH e he) x a b l := by
  let s := SpectralPort.fromSupport H hH e he
  let X := (tensorMass H e 0 0 0 ^ 2+l • 1).det
  have hX : X ≠ 0 := realFreeDet_ne H hH e he l hl
  have ht : 0 ≤ s.T l := by
    rw [s.exact_positive_decomposition l hl]
    exact Finset.sum_nonneg (fun i _ => div_nonneg (s.w_nonneg i) (by positivity))
  have h1 : 1+x*s.T l ≠ 0 := (by positivity : 0 < 1+x*s.T l).ne'
  have h2 : 1+(x+a+b)*s.T l ≠ 0 := (by positivity : 0 < 1+(x+a+b)*s.T l).ne'
  unfold realMixedRelativeLog mixedLog
  rw [realLoadedDet_factor H hH e he x a 0 l hx ha (by norm_num) hl,
    realLoadedDet_factor H hH e he x 0 b l hx (by norm_num) hb hl,
    realLoadedDet_factor H hH e he x 0 0 l hx (by norm_num) (by norm_num) hl,
    realLoadedDet_factor H hH e he x a b l hx ha hb hl]
  simp only [add_zero]
  have hR : (X*(1+(x+a)*s.T l)^8*(X*(1+(x+b)*s.T l)^8)) /
      (X*(1+x*s.T l)^8*(X*(1+(x+a+b)*s.T l)^8)) =
      (mixedRatio (s.T l) x a b)^8 := by
    unfold mixedRatio
    field_simp [hX,h1,h2]
  rw [hR, Real.log_pow]
  change (8:ℝ)*Real.log (mixedRatio (s.T l) x a b) = _
  rfl

/-- The two signs match the pinned manuscript: heat 0−A−B+AB,
log A+B−0−AB, and a factor 1/2 for the fourth-mass coefficient. -/
theorem realMixedRelativeLog_tail (H : Matrix ι ι ℝ) (hH : H.PosDef) (e : ι → ℝ)
    (he : ∑ i, e i^2=1) (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun l : ℝ => l^2*realMixedRelativeLog H e x a b l) atTop
      (𝓝 (fourArm (squaredLoadTrace H e 4 x) a b/2)) := by
  rw [fourArm_trace_fourth H e he x a b hx ha hb]
  have ht := (mixedLog_tail (SpectralPort.fromSupport H hH e he) x a b hx ha hb).const_mul 8
  have h := ht.congr' (show (fun l => 8*(l^2*mixedLog (SpectralPort.fromSupport H hH e he) x a b l))
      =ᶠ[atTop] (fun l => l^2*realMixedRelativeLog H e x a b l) from by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with l hl
    rw [realMixedRelativeLog_bridge H hH e he x a b l hx ha hb hl]
    ring)
  convert h using 1
  ring

#print axioms port_scaled_atTop
#print axioms mixedLog_tail
#print axioms realMixedRelativeLog_bridge
#print axioms realMixedRelativeLog_tail


section Heat
open scoped Matrix.Norms.Operator
open NormedSpace
variable {J : Type*} [Fintype J] [DecidableEq J]

private def trCLM : Matrix J J ℝ →L[ℝ] ℝ :=
  (Matrix.traceLinearMap (R:=ℝ) (n:=J) (α:=ℝ)).toContinuousLinearMap

private def trRightMulCLM (B : Matrix J J ℝ) : Matrix J J ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A => (A*B).trace
     map_add' := fun A A' => by rw [Matrix.add_mul,Matrix.trace_add]
     map_smul' := fun r A => by rw [Matrix.smul_mul,Matrix.trace_smul,RingHom.id_apply] } :
      Matrix J J ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

def finiteHeat (S : Matrix J J ℝ) (t : ℝ) : ℝ := (exp (t • (-S))).trace

theorem finiteHeat_hasDeriv (S : Matrix J J ℝ) (t : ℝ) :
    HasDerivAt (finiteHeat S) (exp (t • (-S))*(-S)).trace t := by
  exact (trCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (-S) t) :
    HasDerivAt _ _ t)

theorem finiteHeat_second (S : Matrix J J ℝ) :
    HasDerivAt (deriv (finiteHeat S)) (S^2).trace 0 := by
  have hEq : deriv (finiteHeat S) = fun t => (exp (t • (-S))*(-S)).trace :=
    funext (fun t => (finiteHeat_hasDeriv S t).deriv)
  rw [hEq]
  have h := (trRightMulCLM (-S)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const (-S) 0)
  change HasDerivAt (fun t => (exp (t • (-S))*(-S)).trace)
    ((exp ((0:ℝ) • (-S))*(-S))*(-S)).trace 0 at h
  simpa only [zero_smul,exp_zero,Matrix.one_mul,Matrix.neg_mul,Matrix.mul_neg,neg_neg,← pow_two,neg_sq] using h

def microscopicMixedHeat (H : Matrix ι ι ℝ) (e : ι → ℝ) (x a b t : ℝ) : ℝ :=
  fourArm (fun u v => finiteHeat (tensorMass H e (Real.sqrt x) (Real.sqrt u) (Real.sqrt v)^2) t) a b

private theorem mixedHeat_at_zero (H : Matrix ι ι ℝ) (e : ι → ℝ) (x a b : ℝ) :
    microscopicMixedHeat H e x a b 0 = 0 := by
  simp only [microscopicMixedHeat,fourArm,finiteHeat,zero_smul,exp_zero,sub_self,zero_sub,neg_add_cancel]

private theorem mixedHeat_deriv_formula (H : Matrix ι ι ℝ) (e : ι → ℝ) (x a b t : ℝ) :
    HasDerivAt (microscopicMixedHeat H e x a b)
      (fourArm (fun u v => deriv (finiteHeat
        (tensorMass H e (Real.sqrt x) (Real.sqrt u) (Real.sqrt v)^2)) t) a b) t := by
  let f := fun u v => finiteHeat (tensorMass H e (Real.sqrt x) (Real.sqrt u) (Real.sqrt v)^2)
  have h (u v : ℝ) : HasDerivAt (f u v) (deriv (f u v) t) t :=
    (finiteHeat_hasDeriv _ t).differentiableAt.hasDerivAt
  exact (((h 0 0).fun_sub (h a 0)).fun_sub (h 0 b)).fun_add (h a b)

theorem microscopicMixedHeat_first_zero (H : Matrix ι ι ℝ) (e : ι → ℝ)
    (he : ∑ i, e i^2=1) (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    deriv (microscopicMixedHeat H e x a b) 0 = 0 := by
  rw [(mixedHeat_deriv_formula H e x a b 0).deriv]
  have h (S : Matrix (ι×Copy) (ι×Copy) ℝ) : deriv (finiteHeat S) 0 = -S.trace := by
    rw [(finiteHeat_hasDeriv S 0).deriv,zero_smul,exp_zero,Matrix.one_mul,Matrix.trace_neg]
  simp only [h]
  have hZ := fourArm_trace_sq_zero H e he x a b hx ha hb
  unfold fourArm squaredLoadTrace at *
  linarith

theorem microscopicMixedHeat_second (H : Matrix ι ι ℝ) (e : ι → ℝ)
    (he : ∑ i, e i^2=1) (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasDerivAt (deriv (microscopicMixedHeat H e x a b)) (16*a*b) 0 := by
  let f := fun u v => finiteHeat (tensorMass H e (Real.sqrt x) (Real.sqrt u) (Real.sqrt v)^2)
  have hEq : deriv (microscopicMixedHeat H e x a b) = (fun t => fourArm
      (fun u v => deriv (f u v) t) a b) := funext (fun t => (mixedHeat_deriv_formula H e x a b t).deriv)
  rw [hEq,← fourArm_trace_fourth H e he x a b hx ha hb]
  have h (u v : ℝ) : HasDerivAt (deriv (f u v)) (squaredLoadTrace H e 4 x u v) 0 := by
    unfold squaredLoadTrace
    have hh : (tensorMass H e (Real.sqrt x) (Real.sqrt u) (Real.sqrt v)^2)^2 =
        tensorMass H e (Real.sqrt x) (Real.sqrt u) (Real.sqrt v)^4 := by rw [← pow_mul]
    have ht := finiteHeat_second (tensorMass H e (Real.sqrt x) (Real.sqrt u) (Real.sqrt v)^2)
    rw [hh] at ht
    exact ht
  exact (((h 0 0).fun_sub (h a 0)).fun_sub (h 0 b)).fun_add (h a b)

theorem microscopicMixedHeat_coefficient (H : Matrix ι ι ℝ) (e : ι → ℝ)
    (he : ∑ i, e i^2=1) (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun t => microscopicMixedHeat H e x a b t/t^2) (𝓝[>] 0) (𝓝 (8*a*b)) := by
  let f := microscopicMixedHeat H e x a b
  have f0 : f 0 = 0 := mixedHeat_at_zero H e x a b
  have f'0 : deriv f 0 = 0 := microscopicMixedHeat_first_zero H e he x a b hx ha hb
  have hf' (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (mixedHeat_deriv_formula H e x a b t).differentiableAt.hasDerivAt
  have hf : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto f (𝓝 0) (𝓝 (f 0)) := (hf' 0).continuousAt.tendsto
    rw [f0] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t^2) := continuous_id.pow 2
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  have hg' (t : ℝ) : HasDerivAt (fun u : ℝ => u^2) (2*t) t := by
    simpa [pow_one] using hasDerivAt_pow 2 t
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), 2*t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) (show 0<t from ht).ne'
  have hL := ((microscopicMixedHeat_second H e he x a b hx ha hb).tendsto_slope_zero_right).div_const 2
  have hd : Tendsto (fun t : ℝ => deriv f t/(2*t)) (𝓝[>] 0) (𝓝 (8*a*b)) := by
    change Tendsto (fun t : ℝ => (t⁻¹ • (deriv f (0+t)-deriv f 0))/2)
      (𝓝[>] 0) (𝓝 ((16*a*b)/2)) at hL
    simp only [zero_add,f'0,sub_zero,smul_eq_mul] at hL
    convert hL using 1
    · funext t
      rw [div_eq_mul_inv, mul_inv]
      ring
    · ring
  exact HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall hf') (Eventually.of_forall hg') hn hf hg hd

end Heat

section FourDimensionalMeasure
open SAQG.Full.Dynamics

abbrev Momentum4 := (ℝ×ℝ)×(ℝ×ℝ)

def radiusSq4 (k : Momentum4) : ℝ := magSq k.1+magSq k.2

theorem gaussianPlane_exact (t : ℝ) (ht : 0 < t) :
    (∫ k : ℝ×ℝ, Real.exp (-t*magSq k)) = Real.pi/t := by
  have h (k : ℝ×ℝ) :
      Real.exp (-t*magSq k) = Real.exp (-t*k.1^2)*Real.exp (-t*k.2^2) := by
    rw [← Real.exp_add]
    congr 1
    unfold magSq
    ring
  simp_rw [h]
  rw [Measure.volume_eq_prod,integral_prod_mul (fun x : ℝ => Real.exp (-t*x^2))
    (fun x : ℝ => Real.exp (-t*x^2)),integral_gaussian,← pow_two,Real.sq_sqrt (by positivity)]

/-- True four-dimensional Euclidean Gaussian volume, including the
Fourier denominator and the separate proper-time 1/t. -/
theorem gaussian4_heat_measure (t : ℝ) (ht : 0 < t) :
    ((∫ k : Momentum4, Real.exp (-t*radiusSq4 k))/(2*Real.pi)^4)/t =
      1/(16*Real.pi^2*t^3) := by
  have h (k : Momentum4) : Real.exp (-t*radiusSq4 k) =
    Real.exp (-t*magSq k.1)*Real.exp (-t*magSq k.2) := by
    rw [← Real.exp_add]
    congr 1
    unfold radiusSq4
    ring
  simp_rw [h]
  rw [Measure.volume_eq_prod,integral_prod_mul (fun x : ℝ×ℝ => Real.exp (-t*magSq x))
    (fun x : ℝ×ℝ => Real.exp (-t*magSq x)),gaussianPlane_exact t ht]
  field_simp [ht.ne',Real.pi_ne_zero]
  ring

/-- The stated flat-vacuum convention: per Clifford component, common
mass law, four-arm heat signs, and Gaussian trace per flat 4-volume.
No adjustable local ab term is inserted in this expression. -/
def cutoffFreeFlatDensity (H : Matrix ι ι ℝ) (e : ι → ℝ) (p x a b t : ℝ) : ℝ :=
  (p-4)*(microscopicMixedHeat H e x a b t/8)*
    (((∫ k : Momentum4, Real.exp (-t*radiusSq4 k))/(2*Real.pi)^4)/t)

theorem flatDensity_log_residue (H : Matrix ι ι ℝ) (e : ι → ℝ)
    (he : ∑ i, e i^2=1) (p x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun t => t*cutoffFreeFlatDensity H e p x a b t) (𝓝[>] 0)
      (𝓝 ((p-4)*a*b/(16*Real.pi^2))) := by
  have h0 := (microscopicMixedHeat_coefficient H e he x a b hx ha hb).div_const 8
  have h := (h0.const_mul (p-4)).div_const (16*Real.pi^2)
  have hE : (fun t => ((p-4)*(microscopicMixedHeat H e x a b t/t^2/8))/(16*Real.pi^2))
      =ᶠ[𝓝[>] 0] fun t => t*cutoffFreeFlatDensity H e p x a b t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    unfold cutoffFreeFlatDensity
    rw [gaussian4_heat_measure t ht']
    field_simp [ht'.ne',Real.pi_ne_zero]
  have hh := h.congr' hE
  convert hh using 1
  ring

theorem flatDensity_four_cancels (H : Matrix ι ι ℝ) (e : ι → ℝ) (x a b t : ℝ) :
    cutoffFreeFlatDensity H e 4 x a b t = 0 := by simp [cutoffFreeFlatDensity]

end FourDimensionalMeasure

#print axioms microscopicMixedHeat_second
#print axioms microscopicMixedHeat_coefficient
#print axioms gaussian4_heat_measure
#print axioms flatDensity_log_residue


/-- A nonzero 1/t residue forces actual failure of local integrability
at the UV endpoint, not just a formal power count. -/
theorem nonintegrable_of_log_residue (f : ℝ → ℝ) (r ε : ℝ) (hr : r ≠ 0) (hε : 0 < ε)
    (h : Tendsto (fun t : ℝ => t*f t) (𝓝[>] 0) (𝓝 r)) :
    ¬ IntegrableOn f (Ioo 0 ε) := by
  intro hI
  have hr' : 0 < ‖r‖/2 := by positivity [norm_pos_iff.mpr hr]
  have hevt : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖r‖/2 < ‖t*f t‖ :=
    h.norm.eventually (lt_mem_nhds (by linarith : ‖r‖/2 < ‖r‖))
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hevt
  let a := min ε b
  have ha : 0 < a := lt_min hε hb
  have hI' : IntegrableOn f (Ioo 0 a) := hI.mono_set (Ioo_subset_Ioo_right (min_le_left _ _))
  have hM : IntegrableOn (fun t : ℝ => (‖r‖/2)*t⁻¹) (Ioo 0 a) := by
    apply hI'.norm.mono' (show Measurable (fun t : ℝ => (‖r‖/2)*t⁻¹) by fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a:=(0:ℝ)) (b:=a))] with t ht
    have hh : ‖r‖/2 < ‖t*f t‖ := hsub ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
    have htNorm : ‖t‖ = t := by rw [Real.norm_eq_abs,abs_of_pos ht.1]
    rw [norm_mul,htNorm] at hh
    have ht0 : 0 < t := ht.1
    have hh0 := mul_nonneg hr'.le (inv_nonneg.mpr ht0.le)
    rw [Real.norm_eq_abs,abs_of_nonneg hh0,← div_eq_mul_inv]
    exact (div_le_iff₀ ht0).2 (by simpa only [mul_comm] using hh.le)
  have hscaled := hM.const_mul (‖r‖/2)⁻¹
  have hInv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo 0 a) := by
    change Integrable (fun t : ℝ => t⁻¹) (volume.restrict (Ioo 0 a))
    simpa only [← mul_assoc,inv_mul_cancel₀ hr'.ne',one_mul] using hscaled
  have hPow : IntegrableOn (fun t : ℝ => t ^ (-1:ℝ)) (Ioo 0 a) := by
    simpa only [Real.rpow_neg_one] using hInv
  exact (lt_irrefl (-1:ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff ha).1 hPow)

theorem flatDensity_mixed_not_integrable (H : Matrix ι ι ℝ) (e : ι → ℝ)
    (he : ∑ i, e i^2=1) (p x a b ε : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hε : 0 < ε) (hp : p ≠ 4) :
    ¬ IntegrableOn (cutoffFreeFlatDensity H e p x a b) (Ioo 0 ε) := by
  have hP : (p-4)*a*b/(16*Real.pi^2) ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hp) ha.ne') hb.ne') (by positivity)
  exact nonintegrable_of_log_residue _ _ _ hP hε (flatDensity_log_residue H e he p x a b hx ha.le hb.le)

#print axioms flatDensity_mixed_not_integrable

end SAQG.Quantum.MicroscopicHeat
