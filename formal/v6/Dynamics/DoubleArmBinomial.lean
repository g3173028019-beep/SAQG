import Dynamics.DoubleArmReflectionGround
import Mathlib.Data.Nat.Choose.Sum

/-! The exactly normalized spin coherent preparation in the same
magnetic basis. Its binomial second and fourth moments come from the
actual fair-split recurrence, not a Gaussian assumption. -/
noncomputable section
open Matrix Set MeasureTheory
namespace SAQG.Full.Dynamics.DoubleArm

def imbalanceMoment (ψ : State N) (m : ℕ) : ℝ :=
  ∑ i, (ψ i)^2*(imbalance i)^m

def centeredExpectation (N : ℕ) (f : ℝ→ℝ) : ℝ :=
  (∑ i ∈ Finset.range (N+1), (N.choose i:ℝ)*f (2*(i:ℝ)-(N:ℝ)))/(2:ℝ)^N

private theorem choose_cast_sum (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), (N.choose i:ℝ))=(2:ℝ)^N := by
  exact_mod_cast Nat.sum_range_choose N

theorem centeredExpectation_unit (N : ℕ) : centeredExpectation N (fun _ => 1)=1 := by
  unfold centeredExpectation
  simp only [mul_one,choose_cast_sum,div_self (pow_ne_zero _ (by norm_num : (2:ℝ)≠0))]

theorem centeredExpectation_succ (N : ℕ) (f : ℝ→ℝ) :
    centeredExpectation (N+1) f =
      (centeredExpectation N (fun t => f (t-1))+centeredExpectation N (fun t => f (t+1)))/2 := by
  have hh := Finset.sum_choose_succ_mul (fun i j => f ((i:ℝ)-(j:ℝ))) N
  have l : (∑ i ∈ Finset.range (N+2), ((N+1).choose i:ℝ)*f ((i:ℝ)-((N+1-i:ℕ):ℝ))) =
      ∑ i ∈ Finset.range (N+2), ((N+1).choose i:ℝ)*f (2*(i:ℝ)-((N+1:ℕ):ℝ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_sub (by have := Finset.mem_range.1 hi; omega : i≤N+1)]
    congr 2
    ring
  have a : (∑ i ∈ Finset.range (N+1), (N.choose i:ℝ)*f ((i:ℝ)-((N+1-i:ℕ):ℝ))) =
      ∑ i ∈ Finset.range (N+1), (N.choose i:ℝ)*f (2*(i:ℝ)-(N:ℝ)-1) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_sub (by have := Finset.mem_range.1 hi; omega : i≤N+1),Nat.cast_add,Nat.cast_one]
    congr 2
    ring
  have b : (∑ i ∈ Finset.range (N+1), (N.choose i:ℝ)*f (((i+1:ℕ):ℝ)-((N-i:ℕ):ℝ))) =
      ∑ i ∈ Finset.range (N+1), (N.choose i:ℝ)*f (2*(i:ℝ)-(N:ℝ)+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_sub (by have := Finset.mem_range.1 hi; omega : i≤N),Nat.cast_add,Nat.cast_one]
    congr 2
    ring
  have hEq :
      (∑ i ∈ Finset.range (N+2), ((N+1).choose i:ℝ)*f (2*(i:ℝ)-((N+1:ℕ):ℝ))) =
      (∑ i ∈ Finset.range (N+1), (N.choose i:ℝ)*f (2*(i:ℝ)-(N:ℝ)-1)) +
      (∑ i ∈ Finset.range (N+1), (N.choose i:ℝ)*f (2*(i:ℝ)-(N:ℝ)+1)) :=
    l.symm.trans (hh.trans (congrArg₂ (·+·) a b))
  unfold centeredExpectation
  rw [hEq,pow_succ]
  ring

theorem centeredExpectation_add (N : ℕ) (f g : ℝ→ℝ) :
    centeredExpectation N (fun x => f x+g x)=centeredExpectation N f+centeredExpectation N g := by
  unfold centeredExpectation
  simp only [mul_add,Finset.sum_add_distrib,add_div]

theorem centeredExpectation_scale (N : ℕ) (a : ℝ) (f : ℝ→ℝ) :
    centeredExpectation N (fun x => a*f x)=a*centeredExpectation N f := by
  unfold centeredExpectation
  have h (i : ℕ) : (N.choose i:ℝ)*(a*f (2*(i:ℝ)-(N:ℝ))) =
      a*((N.choose i:ℝ)*f (2*(i:ℝ)-(N:ℝ))) := by ring
  simp_rw [h,← Finset.mul_sum]
  ring

theorem centeredExpectation_second (N : ℕ) :
    centeredExpectation N (fun t => t^2)=(N:ℝ) := by
  induction N with
  | zero => simp [centeredExpectation]
  | succ n ih =>
    rw [centeredExpectation_succ]
    have h : (fun t : ℝ => (1/2)*((t-1)^2+(t+1)^2))=(fun t : ℝ => t^2+1) := by
      funext t; ring
    rw [show (centeredExpectation n (fun t => (t-1)^2)+centeredExpectation n (fun t => (t+1)^2))/2 =
        (1/2)*(centeredExpectation n (fun t => (t-1)^2)+centeredExpectation n (fun t => (t+1)^2))
      by ring]
    rw [← centeredExpectation_add,← centeredExpectation_scale,h,centeredExpectation_add,ih,
      centeredExpectation_unit,Nat.cast_succ]

theorem centeredExpectation_fourth (N : ℕ) :
    centeredExpectation N (fun t => t^4)=3*(N:ℝ)^2-2*(N:ℝ) := by
  induction N with
  | zero => simp [centeredExpectation]
  | succ n ih =>
    rw [centeredExpectation_succ]
    have h : (fun t : ℝ => (1/2)*((t-1)^4+(t+1)^4))=(fun t : ℝ => (t^4+(6:ℝ)*t^2)+1) := by
      funext t; ring
    set L := centeredExpectation n (fun t => (t-1)^4)
    set R := centeredExpectation n (fun t => (t+1)^4)
    rw [show (L+R)/2=(1/2)*(L+R) by ring]
    dsimp [L,R]
    rw [← centeredExpectation_add,← centeredExpectation_scale,h,centeredExpectation_add,
      centeredExpectation_add,centeredExpectation_scale,ih,centeredExpectation_second,
      centeredExpectation_unit,Nat.cast_succ]
    ring

def coherentWeight (N : ℕ) (i : Fin (N+1)) : ℝ := (N.choose i.val:ℝ)/(2:ℝ)^N
def coherentState (N : ℕ) : State N := fun i => Real.sqrt (coherentWeight N i)

theorem coherentState_sq (N : ℕ) (i : Fin (N+1)) :
    (coherentState N i)^2=coherentWeight N i := by unfold coherentState coherentWeight; rw [Real.sq_sqrt (by positivity)]

theorem coherentState_norm (N : ℕ) : normSq (coherentState N)=1 := by
  unfold normSq dotProduct
  simp_rw [← pow_two,coherentState_sq,coherentWeight,← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (N.choose i : ℝ)),choose_cast_sum]
  exact div_self (pow_ne_zero _ (by norm_num))

theorem coherentState_imbalanceMoment (N m : ℕ) :
    imbalanceMoment (coherentState N) m =
      centeredExpectation N (fun t => t^m)/(2*spinRadius N)^m := by
  unfold imbalanceMoment
  simp_rw [coherentState_sq,coherentWeight,imbalance,magneticLabel]
  have he (i : Fin (N+1)) :
      ((i.val:ℝ)-spinJ N)/spinRadius N =
        (2*(i.val:ℝ)-(N:ℝ))/(2*spinRadius N) := by
    unfold spinJ
    by_cases h : spinRadius N=0
    · simp [h]
    · field_simp [h] <;> ring
  simp_rw [he,div_pow]
  have he' (i : Fin (N+1)) :
      (N.choose i.val:ℝ)/(2:ℝ)^N*((2*(i.val:ℝ)-(N:ℝ))^m/(2*spinRadius N)^m) =
        (((N.choose i.val:ℝ)*(2*(i.val:ℝ)-(N:ℝ))^m)/(2:ℝ)^N)/(2*spinRadius N)^m := by ring
  simp_rw [he',← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (N.choose i : ℝ)*(2*(i:ℝ)-(N:ℝ))^m)]
  rfl

theorem coherentState_imbalance_two_four (N : ℕ) (hN : 0<N) :
    imbalanceMoment (coherentState N) 2 = 1/(2*(spinJ N+1)) ∧
      imbalanceMoment (coherentState N) 4 ≤ 3/(4*(spinJ N+1)^2) := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hj := spinJ_pos hN
  have hR := spinRadius_pos hN
  have hRs : (spinRadius N)^2=spinJ N*(spinJ N+1) := Real.sq_sqrt (by positivity)
  have hNR : (N:ℝ)=2*spinJ N := by unfold spinJ; ring
  have h2 : (2*spinRadius N)^2 = 4*(spinJ N*(spinJ N+1)) := by rw [mul_pow,hRs]; ring
  have h4 : (2*spinRadius N)^4 = (4*(spinJ N*(spinJ N+1)))^2 := by
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,h2]
  constructor
  · rw [coherentState_imbalanceMoment,centeredExpectation_second,h2,hNR]
    field_simp
    <;> ring
  · rw [coherentState_imbalanceMoment,centeredExpectation_fourth,h4]
    have hz : 0<(4*(spinJ N*(spinJ N+1)))^2 := by positivity
    calc
      _ ≤ (3*(N:ℝ)^2)/(4*(spinJ N*(spinJ N+1)))^2 :=
        div_le_div_of_nonneg_right (by linarith) hz.le
      _ = _ := by rw [hNR]; field_simp <;> ring

#print axioms centeredExpectation_second
#print axioms centeredExpectation_fourth
#print axioms coherentState_norm
#print axioms coherentState_imbalance_two_four
end SAQG.Full.Dynamics.DoubleArm
