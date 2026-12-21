import Gravity.MaterialNashTorusGradeInterpolation
import Mathlib.Analysis.Complex.OperatorNorm

/-! Literal torus composition by id plus a real periodic displacement.
The displacement coordinates are the real parts of actual torus
profiles, allowing the same complex Haar coefficient grades. -/
noncomputable section
open Finset Function UnitAddTorus
open scoped BigOperators Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "T" => Torus ι
local notation "X" => Plane ι

def actualTorusShift (u : ι→C(T,ℂ)) : C(T,T) where
  toFun z i := z i+((u i z).re : UnitAddCircle)
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact (continuous_apply i).add ((AddCircle.continuous_mk' (1:ℝ)).comp
      (Complex.continuous_re.comp (u i).continuous))

def actualTorusComposition (f : C(T,ℂ)) (u : ι→C(T,ℂ)) : C(T,ℂ) :=
  f.comp (actualTorusShift u)

def shiftedLift (u : ι→C(T,ℂ)) (x : X) : X :=
  x+fun i=>(torusLift (u i) x).re

theorem actual_torus_composition_lift (f : C(T,ℂ)) (u : ι→C(T,ℂ)) :
    torusLift (actualTorusComposition f u)=torusLift f ∘ shiftedLift u := by
  funext x
  change f (actualTorusShift u (torusWrap x))=f (torusWrap (shiftedLift u x))
  congr 1

private def injectRe (i : ι) : ℂ→L[ℝ]X :=
  (ContinuousLinearMap.single ℝ (fun _ : ι=>ℝ) i).comp Complex.reCLM

private theorem injectRe_norm_le (i : ι) : ‖injectRe i‖≤1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [Complex.reCLM_norm,mul_one]
  exact ContinuousLinearMap.norm_single_le_one ℝ (fun _ : ι=>ℝ) i

private theorem shift_lift_expansion (u : ι→C(T,ℂ)) :
    shiftedLift u=id + ∑ i : ι, injectRe i ∘ torusLift (u i) := by
  funext x j
  change x j+(torusLift (u j) x).re =
    ((id : X→X) + ∑ i : ι, (injectRe i : ℂ→X) ∘ torusLift (u i)) x j
  simp only [Pi.add_apply,id_eq,Finset.sum_apply,Function.comp_apply,injectRe,
    ContinuousLinearMap.comp_apply]
  have E (i : ι) : (ContinuousLinearMap.single ℝ (fun _ : ι=>ℝ) i)
      (Complex.reCLM (torusLift (u i) x)) j =
      if i=j then (torusLift (u i) x).re else 0 := by
    by_cases H : i=j
    · subst i
      simp [ContinuousLinearMap.single]
    · simp [ContinuousLinearMap.single,H]
  simp only [E,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem actual_shift_lift_smooth (u : ι→C(T,ℂ)) (U : ∀ i,TorusRapid (u i)) :
    ContDiff ℝ ∞ (shiftedLift u) := by
  let h : ι→X→X := fun i=>injectRe i ∘ torusLift (u i)
  rw [shift_lift_expansion]
  change ContDiff ℝ ∞ ((id : X→X)+∑ i,h i)
  have E : (∑ i,h i) = fun x => ∑ i,h i x := by funext x; rw [Finset.sum_apply]
  rw [E]
  exact contDiff_id.add (ContDiff.sum (s:=Finset.univ) (fun i _ =>
    (injectRe i).contDiff.comp (actual_torus_rapid_classically_smooth (u i) (U i)).1))

private theorem nash_id_deriv_two (k : ℕ) :
    iteratedFDeriv ℝ (k+2) (id : X→X) = 0 := by
  have E : iteratedFDeriv ℝ 1 (id : X→X)=fun _=>iteratedFDeriv ℝ 1 (id : X→X) 0 := by
    funext x
    ext1 m
    rw [iteratedFDeriv_one_apply,iteratedFDeriv_one_apply,fderiv_id,fderiv_id]
  induction k with
  | zero =>
    funext x
    ext1 m
    change iteratedFDeriv ℝ (1+1) (id : X→X) x m = 0
    rw [iteratedFDeriv_succ_apply_left,E]
    simp only [fderiv_const_apply,zero_apply]
  | succ k ih =>
    funext x
    ext1 m
    change iteratedFDeriv ℝ ((k+2)+1) (id : X→X) x m = 0
    rw [iteratedFDeriv_succ_apply_left,ih]
    change fderiv ℝ (fun _ : X => (0 : X [×(k+2)]→L[ℝ] X)) x (m 0) (Fin.tail m)=0
    simp only [fderiv_const_apply,zero_apply]

private theorem nash_id_deriv_bound (j : ℕ) (J : 1≤j) (x : X) :
    ‖iteratedFDeriv ℝ j (id : X→X) x‖≤1 := by
  cases j with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_one,fderiv_id]
      exact ContinuousLinearMap.norm_id_le
    | succ k =>
      change ‖iteratedFDeriv ℝ (k+2) (id : X→X) x‖≤1
      rw [nash_id_deriv_two]
      simp

theorem actual_shift_lift_derivative_bound (u : ι→C(T,ℂ)) (U : ∀ i,TorusRapid (u i))
    (j : ℕ) (J : 1≤j) (x : X) :
    ‖iteratedFDeriv ℝ j (shiftedLift u) x‖ ≤ (2*Real.pi)^j*torusVectorBudget u j := by
  let h := fun i => injectRe i ∘ torusLift (u i)
  have H (i : ι) : ContDiff ℝ ∞ (h i) :=
    (injectRe i).contDiff.comp (actual_torus_rapid_classically_smooth (u i) (U i)).1
  have Hj (i : ι) : ContDiff ℝ j (h i) := (H i).of_le (by simp)
  have C : ContDiff ℝ j (∑ i,h i) := by
    have E : (∑ i,h i) = fun x => ∑ i,h i x := by funext x; rw [Finset.sum_apply]
    rw [E]
    exact ContDiff.sum (s:=Finset.univ) (fun i _=>Hj i)
  have E : shiftedLift u=id+∑ i,h i := shift_lift_expansion u
  have P (i : ι) :
      ‖iteratedFDeriv ℝ j (h i) x‖ ≤ (2*Real.pi)^j*torusGrade j (u i) := by
    have N := (injectRe i).norm_iteratedFDeriv_comp_left
      (actual_torus_rapid_classically_smooth (u i) (U i)).1.contDiffAt (n:=j) (x:=x) (by simp)
    refine N.trans ?_
    apply (mul_le_mul_of_nonneg_right (injectRe_norm_le i) (norm_nonneg _)).trans
    rw [one_mul]
    exact (actual_torus_rapid_classically_smooth (u i) (U i)).2 j x
  rw [E,iteratedFDeriv_add_apply contDiff_id.contDiffAt C.contDiffAt,
    iteratedFDeriv_sum_apply (fun i _ => (Hj i).contDiffAt)]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ 1+∑ i, (2*Real.pi)^j*torusGrade j (u i) :=
      add_le_add (nash_id_deriv_bound j J x)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>P i))
    _ ≤ _ := by
      rw [← Finset.mul_sum,torusVectorBudget,mul_add,mul_one]
      exact add_le_add_left (one_le_pow₀ (show (1:ℝ)≤2*Real.pi by linarith [Real.pi_gt_three])) _

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_composition_lift
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_shift_lift_smooth
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_shift_lift_derivative_bound
