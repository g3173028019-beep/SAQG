import Gravity.MaterialCKAnalyticDerivative
import Gravity.MaterialCKRealEvaluationAlgebra

/-! The actual convergent formal fixed point, evaluated on a smaller
box, solves the same signed real coupled quasilinear classical PDE.
Both coefficient substitutions and spatial derivatives use the same
real Taylor functions and point, with an explicit source domain. -/
open Finset Set
open MvPowerSeries
open scoped BigOperators NNReal ENNReal
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]

omit [Fintype σ] in
private theorem ckAt_X (x : σ→ℝ) (i : σ) :
    ckAbsAt x (X i) ∧ ckEvalAt x (X i)=x i := by
  classical
  have T (d : σ→₀ℕ) : ckTermAt x (X i) d =
      if d=Finsupp.single i 1 then x i else 0 := by
    by_cases D : d=Finsupp.single i 1
    · subst d
      simp [ckTermAt,coeff_X,ckMonomialAt]
    · simp [ckTermAt,coeff_X,D]
  have H : HasSum (fun d=>ckTermAt x (X i) d) (x i) := by
    simpa only [T] using hasSum_ite_eq (Finsupp.single i 1) (x i)
  have A : HasSum (fun d=>‖ckTermAt x (X i) d‖) ‖x i‖ := by
    convert hasSum_ite_eq (Finsupp.single i 1) ‖x i‖ using 1
    funext d
    simp only [T]
    split <;> simp
  exact ⟨A.summable,H.tsum_eq⟩

omit [Fintype σ] [DecidableEq σ] in
private theorem ckAt_sum {ι : Type*} (x : σ→ℝ) (s : Finset ι)
    (a : ι→MvPowerSeries σ ℝ)
    (H : ∀ i∈s, ckAbsAt x (a i)) :
    ckAbsAt x (∑ i ∈ s,a i) ∧ ckEvalAt x (∑ i ∈ s,a i)=∑ i ∈ s,ckEvalAt x (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ckAbsAt,ckEvalAt,ckTermAt]
  | @insert j s jS IH =>
    obtain ⟨J,E⟩ := IH (fun i hi => H i (mem_insert_of_mem hi))
    obtain ⟨C,F⟩ := ckAt_add (H j (mem_insert_self ..)) J
    simp only [sum_insert jS]
    exact ⟨C,F.trans (congrArg (ckEvalAt x (a j) + ·) E)⟩

omit [Fintype σ] [DecidableEq σ] in
private theorem ckEvalAt_zero_face (t : σ) (f : MvPowerSeries σ ℝ)
    (Z : ∀ d : σ→₀ℕ, d t=0 → coeff d f=0) (x : σ→ℝ) (Xt : x t=0) :
    ckEvalAt x f=0 := by
  have T (d : σ→₀ℕ) : ckTermAt x f d=0 := by
    by_cases h : d t=0
    · simp [ckTermAt,Z d h]
    · have J : t∈d.support := Finsupp.mem_support_iff.mpr h
      have E : ckMonomialAt x d = x t ^ (d t) *
          (d.erase t).prod (fun i n => x i^n) :=
        (Finsupp.mul_prod_erase d t (fun i n => x i^n) J).symm
      rw [ckTermAt,E,Xt,zero_pow h,zero_mul,mul_zero]
  simp [ckEvalAt,T]

omit [Fintype σ] [DecidableEq σ] in
private theorem ck_decrease_uniform_argument_mass {τ : Type*} [Fintype τ]
    (a : τ→MvPowerSeries σ ℝ) {r R : ℝ} (hr : 0<r) (hR : 0<R) :
    ∃ q : ℝ, 0<q ∧ q≤r/4 ∧ ∀ i, (q/r)*ckMassAt (fun _=>r) (a i)≤R := by
  let C : ℝ := 1+∑ i, ckMassAt (fun _=>r) (a i)
  have M (i : τ) : 0≤ckMassAt (fun _=>r) (a i) := tsum_nonneg fun _=>norm_nonneg _
  have Cp : 0<C := by
    unfold C
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _=>M i)
  have UC (i : τ) : ckMassAt (fun _=>r) (a i) ≤ C := by
    unfold C
    exact (Finset.single_le_sum (fun j _=>M j) (Finset.mem_univ i)).trans (by linarith)
  let q := min (r/4) (R*r/(2*C))
  have qb : q ≤ R*r/(2*C) := min_le_right .. 
  have q0 : 0<q := lt_min (by positivity) (by positivity)
  refine ⟨q,q0,min_le_left ..,fun i => ?_⟩
  calc
    _ ≤ (q/r)*C := mul_le_mul_of_nonneg_left (UC i) (by positivity)
    _ ≤ ((R*r/(2*C))/r)*C := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right qb hr.le) Cp.le
    _ = R/2 := by field_simp [ne_of_gt hr,ne_of_gt Cp]
    _ ≤ R := by linarith

omit [Fintype κ] [Fintype σ] in
private theorem actual_ck_args_eval (u : FormalVector σ κ) (x : σ→ℝ) :
    (fun i => ckEvalAt x (ckArguments u i)) = Sum.elim x (fun β => actualCKEval (u β) x) := by
  funext i
  cases i with
  | inl j => exact (ckAt_X x j).2
  | inr β => rfl

private theorem actual_ck_eval_right
    (t : σ) (F : CoupledQuasilinearSeries σ κ) (u : FormalVector σ κ) (x : σ→ℝ)
    (Z : ∀ i, constantCoeff (ckArguments u i)=0)
    (aAbs : ∀ i, ckAbsAt x (ckArguments u i))
    (S : ∀ α, ckAbsAt (fun i => ckMassAt x (ckArguments u i)) (F.source α))
    (B : ∀ α j β, ckAbsAt (fun i => ckMassAt x (ckArguments u i)) (F.coefficient α j β))
    (D : ∀ j β, ckAbsAt x (pderiv j (u β))) (α : κ) :
    ckEvalAt x (formalQRight t F u α) =
      ckEvalAt (Sum.elim x (fun β => actualCKEval (u β) x)) (F.source α) +
        ∑ j ∈ (Finset.univ : Finset σ).erase t, ∑ β : κ,
          ckEvalAt (Sum.elim x (fun β => actualCKEval (u β) x)) (F.coefficient α j β) *
            ckEvalAt x (pderiv j (u β)) := by
  have H := hasSubst_of_constantCoeff_zero (a:=ckArguments u) Z
  have SA := ckAt_subst_of_absMass x H (F.source α) aAbs (S α)
  have Bβ (j : σ) (β : κ) := ckAt_subst_of_absMass x H (F.coefficient α j β) aAbs (B α j β)
  let Y : σ→κ→MvPowerSeries σ ℝ := fun j β =>
    subst (ckArguments u) (F.coefficient α j β) * pderiv j (u β)
  have A (j : σ) (β : κ) : ckAbsAt x (Y j β) :=
    ckAbsAt_mul (Bβ j β).1 (D j β)
  have Cj (j : σ) := ckAt_sum x Finset.univ (Y j) (fun β _ => A j β)
  have C := ckAt_sum x ((Finset.univ : Finset σ).erase t) (fun j => ∑ β : κ,Y j β)
    (fun j _ => (Cj j).1)
  change ckEvalAt x (subst (ckArguments u) (F.source α)+
      ∑ j ∈ (Finset.univ : Finset σ).erase t,∑ β : κ,Y j β) = _
  rw [(ckAt_add SA.1 C.1).2, SA.2, C.2, actual_ck_args_eval]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [(Cj j).2]
  apply Finset.sum_congr rfl
  intro β _
  dsimp only [Y]
  rw [ckEvalAt_mul (Bβ j β).1 (D j β),(Bβ j β).2,actual_ck_args_eval]

theorem actual_normalized_coupled_classical_solution
    (t i₀ : σ) (J : i₀≠t) (c : ℝ) (C : 0≤c) (F : CoupledQuasilinearSeries σ κ)
    (FS : ∀ α, CoeffMajorized (F.source α) ((ckCommonUpper t c).source α))
    (FB : ∀ α j β, CoeffMajorized (F.coefficient α j β) ((ckCommonUpper t c).coefficient α j β))
    (R : ℝ) (R0 : 0<R)
    (S : ∀ α, ckAbsAt (fun _=>R) (F.source α))
    (B : ∀ α j β, ckAbsAt (fun _=>R) (F.coefficient α j β)) :
    ∃ q : ℝ, 0<q ∧ ∃ U : κ→(σ→ℝ)→ℝ,
      (∀ α, AnalyticAt ℝ (U α) (0 : σ→ℝ)) ∧
      (∀ α x, x t=0 → U α x=0) ∧
      ∀ x : σ→ℝ, (∀ j, |x j|<q) →
        (∀ i : σ⊕κ, |(Sum.elim x (fun β=>U β x)) i|≤R) ∧
        ∀ α, HasDerivAt (fun s => U α (Function.update x t s))
          (ckEvalAt (Sum.elim x (fun β=>U β x)) (F.source α) +
            ∑ j ∈ (Finset.univ : Finset σ).erase t, ∑ β : κ,
              ckEvalAt (Sum.elim x (fun β=>U β x)) (F.coefficient α j β) *
                deriv (fun s => U β (Function.update x j s)) (x j)) (x t) := by
  let u := actualFormalCoupledLimit t F
  let a := ckArguments u
  let U := fun α => actualCKEval (u α)
  let g := ckScalarFormal t (ckTangentialSum t) c (ckRowCount t κ)
  have G (α : κ) : CoeffMajorized (u α) g :=
    actual_ck_formal_coupled_limit_bounded_by_constructed_scalar t i₀ J c C F FS FB α
  obtain ⟨r,rp,M⟩ := actual_ck_formal_upper_has_finite_mass (κ:=κ) t c C
  have AS (α : κ) := actual_ck_dominated_series_genuinely_analytic r rp (u α) g (G α) M
  have fixP (α : κ) : timePrimitive t (formalQRight t F u α)=u α :=
    congrFun (actual_coupled_formal_limit_fixes_picard t F) α
  have Face : ZeroNormalSlice t u := by
    intro α d D
    rw [← fixP α]
    exact timePrimitive_initial_plane_zero t _ D
  have PE (α : κ) : pderiv t (u α)=formalQRight t F u α := by
    rw [← fixP α, actual_formal_normal_primitive_right_inverse]
  have Z (i : σ⊕κ) : constantCoeff (a i)=0 := by
    cases i with
    | inl j => simp [a,ckArguments]
    | inr β => change constantCoeff (u β)=0; rw [← coeff_zero_eq_constantCoeff_apply]; exact Face β 0 rfl
  obtain ⟨q,q0,qr,Q⟩ := ck_decrease_uniform_argument_mass a (show 0<(r:ℝ) from rp) R0
  refine ⟨q,q0,U,fun α=>(AS α).1,fun α x Xt=>ckEvalAt_zero_face t (u α) (Face α) x Xt,?_⟩
  intro x Hx
  have rnonneg : 0≤(r:ℝ) := rp.le
  have xr (j : σ) : |x j|<(r:ℝ)/2 := (Hx j).trans_le (qr.trans (by linarith))
  have ar (i : σ⊕κ) : ckAbsAt (fun _=>(r:ℝ)) (a i) := by
    cases i with
    | inl j => exact (ckAt_X _ j).1
    | inr β =>
        unfold ckAbsAt
        simp only [ckTermAt_const_radius_norm _ (show 0≤(r:ℝ) from rp.le),Real.norm_eq_abs]
        exact (AS β).2
  have Aq (i : σ⊕κ) : ckAbsAt x (a i) :=
    ckAbsAt_of_const_radius (show 0≤(r:ℝ) from rp.le)
      (fun j => by rw [Real.norm_eq_abs]; exact (xr j).le.trans (by linarith)) (ar i)
  have MA (i : σ⊕κ) : ckMassAt x (a i)≤R :=
    (ckMassAt_le_linear_of_zero q0.le (show 0<(r:ℝ) from rp)
      (qr.trans (by linarith)) (fun j=>by simpa only [Real.norm_eq_abs] using (Hx j).le)
      (by rw [coeff_zero_eq_constantCoeff_apply]; exact Z i) (ar i)).trans (Q i)
  have Bnd : ∀ i : σ⊕κ, ‖(Sum.elim x (fun β => U β x)) i‖≤R := by
    rw [← actual_ck_args_eval u x]
    exact fun i => (ckEvalAt_le_mass x (a i) (Aq i)).trans (MA i)
  have NM (i : σ⊕κ) : ‖ckMassAt x (a i)‖ ≤ R := by
    have H : 0≤ckMassAt x (a i) := tsum_nonneg fun _=>norm_nonneg _
    rw [Real.norm_of_nonneg H]
    exact MA i
  have SO (α : κ) := ckAbsAt_of_const_radius R0.le (x:=fun i => ckMassAt x (a i))
    NM (S α)
  have BO (α : κ) (j : σ) (β : κ) := ckAbsAt_of_const_radius R0.le (x:=fun i => ckMassAt x (a i))
    NM (B α j β)
  have DP (j : σ) (β : κ) : ckAbsAt x (pderiv j (u β)) := by
    simpa only [ckAbsAt,ckTermAt,ckMonomialAt,Real.norm_eq_abs,actualCKMonomial] using
      actual_ck_eval_formal_derivative_abs_summable r rp (u β) (AS β).2 j x (fun i=>(xr i).le)
  have PD (j : σ) (β : κ) :
      HasDerivAt (fun s => U β (Function.update x j s)) (ckEvalAt x (pderiv j (u β))) (x j) :=
    actual_ck_eval_partial_eq_formal_derivative r rp (u β) (AS β).2 j x xr
  refine ⟨fun i => by simpa only [Real.norm_eq_abs] using Bnd i, fun α => ?_⟩
  have D := PD t α
  rw [PE α,actual_ck_eval_right t F u x Z Aq SO BO DP α] at D
  have E (j : σ) (β : κ) := (PD j β).deriv
  simp only [E]
  exact D

end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.actual_normalized_coupled_classical_solution
