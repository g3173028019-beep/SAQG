import Gravity.MaterialGramConnection
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The fourth pure-time jet enters the genuine covariant B_tt. The Lie
quadratic term [J_t,J_t] vanishes identically, and the noncommutative
actual threefold derivative of U⁻¹U′ leaves U⁻¹ΔU'''' at fixed lower
native target-coordinate jets. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets SAQG.Quantum.MaterialSpatialRank
open Filter
open scoped ContDiff Topology Matrix.Norms.Operator BigOperators
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

theorem actual_pure_temporal_second_form_read (F : ℝ→Laboratory) (U Ui : ℝ→M3) :
    (fun t=>(secondForm F U Ui 1 1 t).2)=
      deriv (fun t=>Ui t*deriv U t) := by
  have H : (fun t=>lieRate U Ui 1 t)=(fun t=>Ui t*deriv U t) := by
    funext t
    unfold lieRate directionalRate
    rw [fderiv_apply_one_eq_deriv]
  funext t
  change compactCovRate (lieRate U Ui 1 t) (lieRate U Ui 1 t)
      (fderiv ℝ (fun q=>lieRate U Ui 1 q) t 1)=_
  unfold compactCovRate bracket
  rw [sub_self,smul_zero,add_zero,H,fderiv_apply_one_eq_deriv]

theorem actual_pure_temporal_lab_second_form_read
    (F : ℝ→Laboratory) (U Ui : ℝ→M3) (i : Fin 5) :
    (fun t=>(secondForm F U Ui 1 1 t).1 i)=iteratedDeriv 2 (fun t=>F t i) := by
  funext t
  rw [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ]
  change fderiv ℝ (fun q=>fderiv ℝ (fun x=>F x i) q 1) t 1=
    deriv (iteratedDeriv 1 (fun x=>F x i)) t
  simp [fderiv_apply_one_eq_deriv,iteratedDeriv_one]

theorem original_actual_temporal_compact_second_form_fourth_response
    (F F' : ℝ→Laboratory) (U Ui U' Ui' : ℝ→M3) (q : ℝ)
    (u4 : ContDiffAt ℝ 4 U q) (u4' : ContDiffAt ℝ 4 U' q)
    (i3 : ContDiffAt ℝ 3 Ui q) (i3' : ContDiffAt ℝ 3 Ui' q)
    (uLow : ∀ n≤3,iteratedDeriv n U' q=iteratedDeriv n U q)
    (iLow : ∀ n≤3,iteratedDeriv n Ui' q=iteratedDeriv n Ui q) :
    iteratedDeriv 2 (fun t=>(secondForm F' U' Ui' 1 1 t).2) q-
      iteratedDeriv 2 (fun t=>(secondForm F U Ui 1 1 t).2) q =
        Ui q*(iteratedDeriv 4 U' q-iteratedDeriv 4 U q) := by
  rw [actual_pure_temporal_second_form_read,actual_pure_temporal_second_form_read]
  have S (f : ℝ→M3) : iteratedDeriv 2 (deriv f)=iteratedDeriv 3 f :=
    (iteratedDeriv_succ' (n:=2) (f:=f)).symm
  rw [S,S]
  change iteratedDeriv 3 (fun t=>Ui' t*deriv U' t) q-
    iteratedDeriv 3 (fun t=>Ui t*deriv U t) q=_
  have d : ContDiffAt ℝ 3 (deriv U) q :=
    (u4.fderiv_right (by decide : (3:ℕ∞ω)+1≤4)).clm_apply
      (contDiffAt_const : ContDiffAt ℝ 3 (fun _ : ℝ=> (1:ℝ)) q)
  have d' : ContDiffAt ℝ 3 (deriv U') q :=
    (u4'.fderiv_right (by decide : (3:ℕ∞ω)+1≤4)).clm_apply
      (contDiffAt_const : ContDiffAt ℝ 3 (fun _ : ℝ=> (1:ℝ)) q)
  have SD (f : ℝ→M3) (n : ℕ) : iteratedDeriv n (deriv f) q=iteratedDeriv (n+1) f q :=
    congrFun (iteratedDeriv_succ' (n:=n) (f:=f)).symm q
  rw [iteratedDeriv_fun_mul i3' d',iteratedDeriv_fun_mul i3 d]
  simp only [show (3:ℕ)+1=4 from rfl,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    Nat.choose, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one,one_mul,
    SD, Nat.reduceAdd,iLow 0 (by decide), iLow 1 (by decide), iLow 2 (by decide), iLow 3 (by decide),
    uLow 1 (by decide), uLow 2 (by decide), uLow 3 (by decide),iteratedDeriv_zero]
  rw [mul_sub]
  abel

#print axioms actual_pure_temporal_second_form_read
#print axioms actual_pure_temporal_lab_second_form_read
#print axioms original_actual_temporal_compact_second_form_fourth_response
end
end SAQG.Sections.Gravity.MaterialGramConnection
