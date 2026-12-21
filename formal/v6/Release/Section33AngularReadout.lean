import Release.Section33TidalTensor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The actual spin-two polarization completeness contraction, exact
Legendre projection and the no-contact cancellation of rev:elastic. -/
namespace SAQG.Release.Section33
open Matrix Finset MeasureTheory
open scoped BigOperators Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
abbrev SpatialDirection := Fin 3→ℝ
abbrev SpatialQuadrupole := Matrix (Fin 3) (Fin 3) ℝ

def spinTwoP2 (x : ℝ) : ℝ := (3*x^2-1)/2

def spinTwoKronecker (i j : Fin 3) : ℝ := if i=j then 1 else 0

def spinTwoQuadrupole (n : SpatialDirection) : SpatialQuadrupole :=
  Matrix.of fun i j=>n i*n j-spinTwoKronecker i j/3

def spinTwoPolarization (i j k l : Fin 3) : ℝ :=
  spinTwoKronecker i k*spinTwoKronecker j l+
    spinTwoKronecker i l*spinTwoKronecker j k-
      (2/3:ℝ)*spinTwoKronecker i j*spinTwoKronecker k l

def spinTwoContract (A B : SpatialQuadrupole) : ℝ :=
  ∑ i,∑ j,∑ k,∑ l,A i j*spinTwoPolarization i j k l*B k l

private theorem spinTwoPolarization_read (B : SpatialQuadrupole) (i j : Fin 3) :
    (∑ k,∑ l,spinTwoPolarization i j k l*B k l)=
      B i j+B j i-(2/3:ℝ)*spinTwoKronecker i j*(∑ k,B k k) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [spinTwoPolarization,spinTwoKronecker,Fin.sum_univ_three] <;> ring

theorem exact_spin_two_axial_contraction (n m : SpatialDirection)
    (hn : ∑ i,(n i)^2=1) (hm : ∑ i,(m i)^2=1) :
    spinTwoContract (spinTwoQuadrupole n) (spinTwoQuadrupole m)=
      (4/3:ℝ)*spinTwoP2 (∑ i,n i*m i) := by
  let A := spinTwoQuadrupole n
  let B := spinTwoQuadrupole m
  have T : (∑ k,B k k)=0 := by
    calc
      _=(∑ k,m k^2)-1 := by
        simp only [B,spinTwoQuadrupole,Matrix.of_apply,spinTwoKronecker,ite_true,
          Finset.sum_sub_distrib,←pow_two,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        norm_num
      _=0 := by rw [hm,sub_self]
  have Sym (i j : Fin 3) : B j i=B i j := by
    change m j*m i-spinTwoKronecker j i/3=m i*m j-spinTwoKronecker i j/3
    have I : spinTwoKronecker j i=spinTwoKronecker i j := by
      by_cases h : i=j
      · subst j; rfl
      · simp [spinTwoKronecker,h,Ne.symm h]
    rw [I]
    ring
  have E : spinTwoContract A B=2*(∑ i,∑ j,A i j*B i j) := by
    unfold spinTwoContract
    calc
      _ = ∑ i,∑ j,A i j*(∑ k,∑ l,spinTwoPolarization i j k l*B k l) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        repeat rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _=>by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun l _=>by ring))
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [spinTwoPolarization_read B i j,Sym i j,T,mul_zero,sub_zero]
        ring
  have Q₀ : (∑ i,∑ j,A i j*B i j)=(∑ i,n i*m i)^2-
      (∑ i,n i^2)/3-(∑ i,m i^2)/3+1/3 := by
    norm_num [A,B,spinTwoQuadrupole,spinTwoKronecker,Fin.sum_univ_three,Matrix.of_apply]
    ring
  change spinTwoContract A B=_
  rw [E,Q₀,hn,hm]
  unfold spinTwoP2
  ring

theorem original_spin_two_tidal_exchange_coefficient (F s : ℝ) (n m : SpatialDirection)
    (hn : ∑ i,n i^2=1) (hm : ∑ i,m i^2=1) :
    (s^3/(4*F))^2*spinTwoContract (spinTwoQuadrupole n) (spinTwoQuadrupole m)=
      s^6/(12*F^2)*spinTwoP2 (∑ i,n i*m i) := by
  rw [exact_spin_two_axial_contraction n m hn hm]
  by_cases h : F=0
  · simp [h]
  · field_simp
    ring

theorem spinTwoP2_integral_zero : (∫ x in (-1:ℝ)..1,spinTwoP2 x)=0 := by
  have D (x : ℝ) (hx : x∈Set.uIcc (-1:ℝ) 1) :
      HasDerivAt (fun t : ℝ=>(t^3-t)/2) (spinTwoP2 x) x := by
    have H := (((hasDerivAt_id x).pow 3).sub (hasDerivAt_id x)).div_const 2
    change HasDerivAt (fun t : ℝ=>(t^3-t)/2) ((3*x^2*1-1)/2) x at H
    have E : (3*x^2*1-1)/2=spinTwoP2 x := by unfold spinTwoP2; ring
    rwa [E] at H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D]
  · norm_num
  · unfold spinTwoP2
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem spinTwoP2_square_integral : (∫ x in (-1:ℝ)..1,(spinTwoP2 x)^2)=2/5 := by
  have D (x : ℝ) (hx : x∈Set.uIcc (-1:ℝ) 1) :
      HasDerivAt (fun t : ℝ=>(9*t^5/5-2*t^3+t)/4) ((spinTwoP2 x)^2) x := by
    have H := (hasDerivAt_id x)
    have S := ((((H.pow 5).const_mul 9).div_const 5).sub ((H.pow 3).const_mul 2)).add H |>.div_const 4
    change HasDerivAt (fun t : ℝ=>(9*t^5/5-2*t^3+t)/4)
        ((9*(5*x^4*1)/5-2*(3*x^2*1)+1)/4) x at S
    have E : (9*(5*x^4*1)/5-2*(3*x^2*1)+1)/4=(spinTwoP2 x)^2 := by unfold spinTwoP2; ring
    rwa [E] at S
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D]
  · norm_num
  · unfold spinTwoP2
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem original_on_axis_spin_two_probability (C : ℝ) :
    let partialIm := (∫ x in (-1:ℝ)..1,spinTwoP2 x*(C*spinTwoP2 x))/(64*Real.pi)
    4*partialIm=C/(40*Real.pi) := by
  intro a
  have E : (fun x=>spinTwoP2 x*(C*spinTwoP2 x))=(fun x=>C*(spinTwoP2 x)^2) := by
    funext x; ring
  simp only [a,E,intervalIntegral.integral_const_mul,spinTwoP2_square_integral]
  field_simp [Real.pi_ne_zero]
  ring

/-- A symmetric linear contact times the fixed eight-derivative helicity
factor has zero spin-two projection at fixed s. The classification of
local four-wave helicity polynomials is not assumed proved here. -/
theorem original_crossing_symmetric_ten_derivative_contact_no_spin_two
    (cs ct cu : ℝ) (sym : ∀ t u : ℝ,cs*(-t-u)+ct*t+cu*u=cs*(-t-u)+ct*u+cu*t)
    (s : ℝ) :
    (∫ x in (-1:ℝ)..1,spinTwoP2 x*
      (cs*s+ct*(s*(x-1)/2)+cu*(-s-(s*(x-1)/2))))=0 := by
  have H := sym 1 0
  have E : ct=cu := by norm_num at H; linarith
  have Eq : (fun x=>spinTwoP2 x*(cs*s+ct*(s*(x-1)/2)+cu*(-s-(s*(x-1)/2))))=
      (fun x=>(cs*s-cu*s)*spinTwoP2 x) := by
    funext x
    rw [E]
    ring
  rw [Eq,intervalIntegral.integral_const_mul,spinTwoP2_integral_zero,mul_zero]

#print axioms exact_spin_two_axial_contraction
#print axioms original_spin_two_tidal_exchange_coefficient
#print axioms original_on_axis_spin_two_probability
#print axioms original_crossing_symmetric_ten_derivative_contact_no_spin_two
end
end SAQG.Release.Section33
