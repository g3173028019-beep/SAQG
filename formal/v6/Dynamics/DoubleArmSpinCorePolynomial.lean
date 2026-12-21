import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! Source §22 low-sector rail. A finite Schwinger spin is first
rotated to the direction-one number basis. These are exact
Krawtchouk polynomial intertwining identities, not a spectral or
large-j limit. The physical magnetic-basis map uses the normalized
monomial weights from the actual coherent/binomial proof. -/
noncomputable section
open Polynomial
namespace SAQG.Full.Dynamics.DoubleArm

def rotatedArmPoly (N k : ℕ) : ℝ[X] :=
  (1+X)^(N-k)*(1-X)^k

def spinOnePolynomial (N : ℕ) (p : ℝ[X]) : ℝ[X] :=
  C (1/2:ℝ)*(C (N:ℝ)*X*p+(1-X^2)*p.derivative)

def spinThreePolynomial (N : ℕ) (p : ℝ[X]) : ℝ[X] :=
  X*p.derivative-C ((N:ℝ)/2)*p

private theorem derivative_power_times_base (p : ℝ[X]) (n : ℕ) :
    p*(p^n).derivative=C (n:ℝ)*p.derivative*p^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,derivative_mul,mul_add]
    have H : p*((p^n).derivative*p)=C (n:ℝ)*p.derivative*p^n*p := by
      rw [← mul_assoc,ih]
    rw [H,Nat.cast_succ,map_add,map_one]
    ring

private theorem polynomial_constant_two : C (2:ℝ)=(2:ℝ[X]) := by
  calc
    C (2:ℝ)=C ((1:ℝ)+1) := by norm_num
    _ = (2:ℝ[X]) := by rw [map_add,map_one]; norm_num

private theorem polynomial_half_times_two : C (1/2:ℝ)*(2:ℝ[X])=1 := by
  rw [← polynomial_constant_two,← map_mul]
  norm_num

theorem rotatedArmPoly_nonzero (N k : ℕ) : rotatedArmPoly N k≠0 := by
  have h : (rotatedArmPoly N k).eval 0=1 := by simp [rotatedArmPoly]
  intro e
  simp [e] at h

theorem rotatedArmPoly_direction_one (N k : ℕ) (hk : k≤N) :
    spinOnePolynomial N (rotatedArmPoly N k) =
      C ((N:ℝ)/2-(k:ℝ))*rotatedArmPoly N k := by
  let U : ℝ[X] := 1+X
  let V : ℝ[X] := 1-X
  let a := N-k
  let b := k
  have hu : U.derivative=1 := by simp [U]
  have hv : V.derivative=-1 := by simp [V]
  have h₁ := derivative_power_times_base U a
  have h₂ := derivative_power_times_base V b
  rw [hu,mul_one] at h₁
  rw [hv,mul_neg,mul_one] at h₂
  have hW : 1-X^2=U*V := by unfold U V; ring
  have e₁ : U*V*((U^a*V^b).derivative) =
      C (a:ℝ)*V*(U^a*V^b)-C (b:ℝ)*U*(U^a*V^b) := by
    rw [derivative_mul,mul_add]
    calc
      _ = (U*(U^a).derivative)*(V*V^b)+(V*(V^b).derivative)*(U*U^a) := by ring
      _ = _ := by rw [h₁,h₂]; ring
  change C (1/2:ℝ)*(C (N:ℝ)*X*(U^a*V^b)+(1-X^2)*(U^a*V^b).derivative)=_
  rw [hW,e₁]
  change C (1/2:ℝ)*(C (N:ℝ)*X*(U^a*V^b)+
    (C (a:ℝ)*V*(U^a*V^b)-C (b:ℝ)*U*(U^a*V^b)))=C ((N:ℝ)/2-(k:ℝ))*(U^a*V^b)
  unfold U V a b
  rw [Nat.cast_sub hk,map_sub]
  have hc : C ((N:ℝ)/2-(k:ℝ))=C (1/2:ℝ)*C (N:ℝ)-C (k:ℝ) := by
    rw [← map_mul,← map_sub]
    congr 1
    ring
  rw [hc]
  linear_combination -(C (k:ℝ)*((1-X)^k*(1+X)^(N-k))) * polynomial_half_times_two

private theorem derivative_of_two_arm_unit_poly (a b : ℕ) :
    (1-X^2)*(((1+X)^a*(1-X)^b : ℝ[X]).derivative) =
      C (a:ℝ)*(1-X)*((1+X)^a*(1-X)^b)-
        C (b:ℝ)*(1+X)*((1+X)^a*(1-X)^b) := by
  let U : ℝ[X] := 1+X
  let V : ℝ[X] := 1-X
  change (1-X^2)*(U^a*V^b).derivative=C (a:ℝ)*V*(U^a*V^b)-C (b:ℝ)*U*(U^a*V^b)
  have hu : U.derivative=1 := by simp [U]
  have hv : V.derivative=-1 := by simp [V]
  have h₁ := derivative_power_times_base U a
  have h₂ := derivative_power_times_base V b
  rw [hu,mul_one] at h₁
  rw [hv,mul_neg,mul_one] at h₂
  rw [derivative_mul,show 1-X^2=U*V by unfold U V; ring,mul_add]
  calc
    _ = (U*(U^a).derivative)*(V*V^b)+(V*(V^b).derivative)*(U*U^a) := by ring
    _ = _ := by rw [h₁,h₂]; ring

/-- Literal interior three-term ladder after the source rotation, before
applying the binomial normalization of the physical magnetic basis. -/
theorem rotatedArmPoly_direction_three_interior (N k : ℕ) (hk₀ : 0<k) (hkN : k<N) :
    spinThreePolynomial N (rotatedArmPoly N k) =
      -(C (1/2:ℝ)*(C ((N-k:ℕ):ℝ)*rotatedArmPoly N (k+1)+C (k:ℝ)*rotatedArmPoly N (k-1))) := by
  let a := N-k-1
  let b := k-1
  let U : ℝ[X] := 1+X
  let V : ℝ[X] := 1-X
  let p := U^a*V^b
  have ha : a+1=N-k := by unfold a; omega
  have hb : b+1=k := by unfold b; omega
  have hab : a+b+2=N := by unfold a b; omega
  have e0 : rotatedArmPoly N k=(1-X^2)*p := by
    unfold rotatedArmPoly p
    rw [← ha,← hb,pow_succ,pow_succ]
    unfold U V
    ring
  have ep : rotatedArmPoly N (k+1)=V^2*p := by
    unfold rotatedArmPoly p
    rw [show N-(k+1)=a by unfold a; omega, show k+1=b+2 by unfold b; omega,pow_add]
    unfold U V
    ring
  have em : rotatedArmPoly N (k-1)=U^2*p := by
    unfold rotatedArmPoly p
    rw [show N-(k-1)=a+2 by unfold a; omega,show k-1=b by rfl,pow_add]
    unfold U V
    ring
  have eD : (1-X^2)*p.derivative=C (a:ℝ)*V*p-C (b:ℝ)*U*p :=
    derivative_of_two_arm_unit_poly a b
  unfold spinThreePolynomial
  have hD₂ : (1-X^2:ℝ[X]).derivative=-(2*X) := by
    norm_num [derivative_pow,polynomial_constant_two]
  rw [e0,ep,em,derivative_mul,hD₂,
    mul_add,show X*((1-X^2)*p.derivative)=X*(C (a:ℝ)*V*p-C (b:ℝ)*U*p) by rw [eD],
    ← ha,← hb,← hab]
  push_cast
  have hCsum : C (((a:ℝ)+(b:ℝ)+2)/2) =
      C (1/2:ℝ)*(C (a:ℝ)+C (b:ℝ)+2) := by
    rw [← polynomial_constant_two,← map_add,← map_add,← map_mul]
    congr 1
    ring
  rw [hCsum]
  simp only [map_add,map_one]
  unfold U V
  linear_combination (X^2*p*(C (a:ℝ)+C (b:ℝ)+2)-X*p*(C (a:ℝ)-C (b:ℝ))) *
    polynomial_half_times_two

#print axioms rotatedArmPoly_nonzero
#print axioms rotatedArmPoly_direction_one
#print axioms rotatedArmPoly_direction_three_interior
end SAQG.Full.Dynamics.DoubleArm
