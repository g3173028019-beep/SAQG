import Gravity.MaterialQuietCompactFrame
import Quantum.MaterialExtrinsic
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Actual SU(3) target membership for the complete moving chart and
the skew-traceless tangent of its genuine logarithmic rate. -/
open Matrix Set Filter NormedSpace
open scoped Matrix Matrix.Norms.Operator ComplexConjugate Topology NNReal
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic (skewTraceless exp_skewTraceless_special actual_off_skew_traceless)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 950000

private theorem skew_add (X Y : M3) (hX : skewTraceless X)
    (hY : skewTraceless Y) : skewTraceless (X+Y) :=
  ⟨by rw [Matrix.conjTranspose_add,hX.1,hY.1,neg_add],
    by rw [Matrix.trace_add,hX.2,hY.2,add_zero]⟩

private theorem skew_A : skewTraceless A := by
  have he : A=off (Complex.I*c) (Complex.I*c) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,off,c,map_mul,Complex.conj_I,neg_mul]
  rw [he]
  exact actual_off_skew_traceless _ _

private theorem skew_t3 : skewTraceless t3 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [t3,Matrix.conjTranspose_apply,neg_div]
  · simp [t3,Matrix.trace_diagonal,Fin.sum_univ_succ,neg_div]

private theorem skew_t2 : skewTraceless t2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [t2,Matrix.conjTranspose_apply,Complex.star_def]
  · norm_num [Matrix.trace,Matrix.diag,t2,Fin.sum_univ_succ]

private theorem skew_T0 (κ : ℝ) : skewTraceless (T0 κ) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T0,Matrix.conjTranspose_apply,neg_div,neg_mul]
  · simp [T0,Matrix.trace_diagonal,Fin.sum_univ_succ,div_eq_mul_inv]
    ring

theorem actual_moving_compact_SU3 (p : ChartParameters) (q : MovingInput) :
    movingU p q∈Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  change movingRegisteredCompact p.κ p.k (cy q) (offOffset q) (centralSource p q+q.2 9)
    (axialSource p q+q.2 10) (p.θ+q.2 11) (q.2 12)∈_
  unfold movingRegisteredCompact P0 G
  have hR : skewTraceless (offOffset q) := by
    rw [literal_off_offset]
    exact actual_off_skew_traceless _ _
  have he : exp (offOffset q)=E (offOffset q) 1 := by simp [E]
  rw [he]
  exact mul_mem (mul_mem (mul_mem
    (mul_mem (exp_skewTraceless_special Q _ (skew_add _ _ skew_A skew_t3))
      (exp_skewTraceless_special t3 _ skew_t3))
    (exp_skewTraceless_special _ _ hR))
    (exp_skewTraceless_special _ _ (skew_T0 p.κ)))
    (mul_mem (mul_mem (exp_skewTraceless_special t3 _ skew_t3)
      (exp_skewTraceless_special t2 _ skew_t2))
      (exp_skewTraceless_special t3 _ skew_t3))

private def entryCLM (i j : Fin 3) : M3→L[ℝ]ℂ :=
  (Matrix.entryLinearMap ℝ ℂ i j).mkContinuous 1 (by
    intro X
    simpa only [Matrix.entryLinearMap_apply,one_mul] using Matrix.norm_apply_le_linfty_opNorm X i j)

private theorem entryCLM_apply (i j : Fin 3) (X : M3) : entryCLM i j X=X i j := rfl

/-- The exact real derivative of the complex determinant at the identity.
This is Jacobi's identity at I, obtained by differentiating the six actual
Leibniz terms rather than assuming a trace-free tangent. -/
theorem complex_three_det_deriv_at_identity {U : ℝ→M3} {D : M3} {s : ℝ}
    (hU : HasDerivAt U D s) (h0 : U s=1) :
    HasDerivAt (fun t => (U t).det) D.trace s := by
  have e (i j : Fin 3) : HasDerivAt (fun t => U t i j) (D i j) s :=
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt s hU
  have h := (((e 0 0).fun_mul (((e 1 1).fun_mul (e 2 2)).fun_sub
      ((e 1 2).fun_mul (e 2 1)))).fun_sub
      ((e 0 1).fun_mul (((e 1 0).fun_mul (e 2 2)).fun_sub
        ((e 1 2).fun_mul (e 2 0))))).fun_add
      ((e 0 2).fun_mul (((e 1 0).fun_mul (e 2 1)).fun_sub
        ((e 1 1).fun_mul (e 2 0))))
  simp only [h0,Matrix.one_apply,show (0:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide,
    show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide,
    show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,ite_true,ite_false,
    mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add,sub_zero,zero_sub] at h
  have ht : D.trace=D 0 0+D 1 1+D 2 2 := by
    simp [Matrix.trace,Matrix.diag,Fin.sum_univ_succ,add_assoc]
  have hE : (fun t : ℝ => (U t).det) = fun t =>
      U t 0 0*(U t 1 1*U t 2 2-U t 1 2*U t 2 1)-
      U t 0 1*(U t 1 0*U t 2 2-U t 1 2*U t 2 0)+
      U t 0 2*(U t 1 0*U t 2 1-U t 1 1*U t 2 0) := by
    funext t
    rw [Matrix.det_fin_three]
    ring
  rw [hE,ht]
  convert h using 1
  ring

private def adjointLinear : M3→ₗ[ℝ]M3 where
  toFun := Matrix.conjTranspose
  map_add' := Matrix.conjTranspose_add
  map_smul' a X := by
    change (a • X)ᴴ=a • Xᴴ
    rw [real_smul_matrix,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal]
    exact (real_smul_matrix a Xᴴ).symm

private theorem adjoint_bound (X : M3) : ‖Xᴴ‖≤3*‖X‖ := by
  have h : ‖Xᴴ‖₊≤(3:NNReal)*‖X‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    apply Finset.sup_le
    intro i hi
    calc
      ∑ j : Fin 3, ‖Xᴴ i j‖₊ ≤ ∑ _j : Fin 3, ‖X‖₊ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Matrix.conjTranspose_apply,nnNorm_star]
        exact Matrix.nnNorm_apply_le_linfty_opNNNorm X j i
      _ = (3:NNReal)*‖X‖₊ := by simp [nsmul_eq_mul]
  exact_mod_cast h

private def adjointCLM : M3→L[ℝ]M3 := adjointLinear.mkContinuous 3 adjoint_bound

theorem normalized_SU3_tangent {U : ℝ→M3} {D : M3} {s : ℝ}
    (hU : HasDerivAt U D s) (h0 : U s=1)
    (h : ∀ᶠ t in 𝓝 s, U t∈Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    skewTraceless D := by
  have h1 : (fun t => U t*(U t)ᴴ)=ᶠ[𝓝 s] fun _ => (1:M3) := by
    filter_upwards [h] with t ht
    exact Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp ht).1
  have hstar := adjointCLM.hasFDerivAt.comp_hasDerivAt s hU
  change HasDerivAt (fun t => (U t)ᴴ) Dᴴ s at hstar
  have hs := ((hU.fun_mul hstar).congr_of_eventuallyEq h1.symm).unique
    (hasDerivAt_const s (1:M3))
  have hdet : (fun t => (U t).det)=ᶠ[𝓝 s] fun _ => (1:ℂ) := by
    filter_upwards [h] with t ht
    exact (Matrix.mem_specialUnitaryGroup_iff.mp ht).2
  refine ⟨?_,((complex_three_det_deriv_at_identity hU h0).congr_of_eventuallyEq hdet.symm).unique
    (hasDerivAt_const s (1:ℂ))⟩
  rw [h0,Matrix.conjTranspose_one,Matrix.mul_one,Matrix.one_mul] at hs
  exact eq_neg_of_add_eq_zero_right hs

theorem actual_moving_inverse_SU3 (p : ChartParameters) (q : MovingInput) :
    movingInv p q∈Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  have hU := actual_moving_compact_SU3 p q
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
  let G₀ : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨movingU p q,hU⟩
  have hc : movingInv p q = (movingU p q)ᴴ := by
    calc
      movingInv p q=movingInv p q*(movingU p q*(movingU p q)ᴴ) := by rw [← Matrix.star_eq_conjTranspose,hu,Matrix.mul_one]
      _=(movingInv p q*movingU p q)*(movingU p q)ᴴ := by rw [Matrix.mul_assoc]
      _=(movingU p q)ᴴ := by rw [moving_actual_inverse,Matrix.one_mul]
  rw [hc]
  exact (star G₀).property

private theorem actual_line_deriv (q v : MovingInput) : HasDerivAt (straight q v) v 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
  change HasDerivAt (straight q v) (1 • v) 0 at h
  simpa only [one_smul] using h

theorem actual_moving_body_tangent (p : ChartParameters) (q v : MovingInput)
    (hU : AnalyticAt ℝ (movingU p) q) :
    skewTraceless (lieRate (movingU p) (movingInv p) v q) := by
  have hd := hU.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (actual_line_deriv q v) (by simp [straight])
  have h := hd.const_mul (movingInv p q)
  exact normalized_SU3_tangent h (by simp [straight,moving_actual_inverse])
    (Filter.Eventually.of_forall fun t => mul_mem (actual_moving_inverse_SU3 p q)
      (actual_moving_compact_SU3 p (straight q v t)))

private def complexTrace : M3→L[ℝ]ℂ :=
  (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap

private theorem derivative_in_skew {f : ℝ→M3} {D : M3} {s : ℝ}
    (hf : HasDerivAt f D s) (h : ∀ᶠ t in 𝓝 s, skewTraceless (f t)) : skewTraceless D := by
  have h1 : (fun t => (f t)ᴴ) =ᶠ[𝓝 s] fun t => -(f t) := h.mono fun _ hx => hx.1
  have hs := adjointCLM.hasFDerivAt.comp_hasDerivAt s hf
  change HasDerivAt (fun t => (f t)ᴴ) Dᴴ s at hs
  have hh := hs.unique (hf.neg.congr_of_eventuallyEq h1)
  have htrace := complexTrace.hasFDerivAt.comp_hasDerivAt s hf
  change HasDerivAt (fun t => (f t).trace) D.trace s at htrace
  have h0 : (fun t => (f t).trace) =ᶠ[𝓝 s] fun _ => (0:ℂ) := h.mono fun _ hx => hx.2
  exact ⟨hh,(htrace.congr_of_eventuallyEq h0.symm).unique (hasDerivAt_const s (0:ℂ))⟩

private theorem skew_smul (a : ℝ) (X : M3) (hX : skewTraceless X) :
    skewTraceless (a • X) := by
  constructor
  · change adjointCLM (a • X)=-(a • X)
    rw [map_smul]
    change a • Xᴴ=_
    rw [hX.1,smul_neg]
  · rw [Matrix.trace_smul,hX.2,smul_zero]

private theorem skew_bracket (X Y : M3) (hX : skewTraceless X) (hY : skewTraceless Y) :
    skewTraceless (bracket X Y) := by
  constructor
  · unfold bracket
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hX.1,hY.1,
      Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_neg,neg_neg,neg_neg,neg_sub]
  · unfold bracket
    rw [Matrix.trace_sub,Matrix.trace_mul_comm X Y,sub_self]

theorem actual_moving_body_second_tangent (p : ChartParameters) (q u v : MovingInput)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) :
    skewTraceless (secondForm (movingLaboratory p) (movingU p) (movingInv p) u v q).2 := by
  let J := lieRate (movingU p) (movingInv p)
  have ht : ∀ᶠ z in 𝓝 q, skewTraceless (J v z) :=
    h.eventually.mono fun z hz => actual_moving_body_tangent p z v hz.compact
  have hT : Tendsto (straight q u) (𝓝 0) (𝓝 q) := by
    simpa [straight] using (actual_line_deriv q u).continuousAt.tendsto
  have hD := (lieRate_analytic h.compact h.inverse v).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (actual_line_deriv q u) (by simp [straight])
  have hd := derivative_in_skew hD (hT.eventually ht)
  have hu := actual_moving_body_tangent p q u h.compact
  have hv := actual_moving_body_tangent p q v h.compact
  exact skew_add _ _ hd (skew_smul (1/2:ℝ) _ (skew_bracket _ _ hu hv))

#print axioms actual_moving_compact_SU3
#print axioms complex_three_det_deriv_at_identity
#print axioms actual_moving_body_tangent
#print axioms actual_moving_body_second_tangent

end
end SAQG.Sections.Gravity.MaterialGramConnection


