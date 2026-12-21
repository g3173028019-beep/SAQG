import Gravity.Screen
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! §24: what the collision measures. Jets are derivatives of the stated single
area action, not generic observations with a known clock coefficient imposed.
The measured positive affine ratio test is additional to the focusing test. -/
namespace SAQG.Sections.Gravity
open Lean.Grind

variable {R : Type} [Lean.Grind.Field R]

theorem null_focus_clock (r xp xpp Z rk rkk J T Ric ir ix half : R)
    (rh : r*ir=1) (xh : xp*ix=1) (hh : 2*half=1)
    (source : T=J*ir)
    (nullVariation : -xp*rkk+(Z-xpp)*rk^2=half*J)
    (warped : Ric= -rkk*ir+half*rk^2*ir^2) :
    Ric=half*T*ix+((xpp-Z)*ir*ix+half*ir^2)*rk^2 := by
  have scaled := congrArg (fun x : R => x*(ir*ix)) nullVariation
  grind

/-- This cancellation is distinctive for the reference Einstein reduction. -/
theorem einstein_null_coefficient (P : SampledHistory (K:=R))
    (r ir iF half : R) (rI : r*ir=1) (fI : P.F*iF=1) (two : 2*half=1) :
    (0 - P.F*half*ir)*ir*iF+half*ir^2=0 := by grind

/-- Differentiate Phi'=Z/X' and impose the independent r Euler equation from
the U=0 sector. Neither the late memory nor any inequality is input here. -/
theorem beacon_mixed_identity (xp xpp Z Zp iu rvru ruv σuv : R) (inv : xp*iu=1)
    (orbit : 2*xp*σuv+2*Z*ruv+Zp*rvru=0) :
    2*σuv + Z*iu*ruv+(Zp*iu-Z*xpp*iu^2)*rvru =
      -(Z*iu^2)*(xp*ruv+xpp*rvru) := by
  have shifted := congrArg (fun x : R => x*iu) orbit
  grind

/-- Determinant in the finite shared response with branch numerator/denominator
as actually chosen before taking a root. -/
theorem collision_branch_square (p q inv : R) (h : (1+p*q)*inv=1) :
    1-4*p*q*inv^2 = ((1-p*q)*inv)^2 := by
  have squared := congrArg (fun x : R => x*x) h
  grind

/-- Factors in the exact trajectory Jacobian cancel D rather than expanding
for weak pulses. uξ, vη are nonzero in the regular comparison window. -/
theorem collision_flux_jacobian (factor e2 ie2 p2 q2 uξ vη iu iv D iD a b uη vξ : R)
    (inv1 : uξ*iu=1) (inv2 : vη*iv=1) (inv3 : D*iD=1) (inve : e2*ie2=1)
    (ap : p2=a*ie2*iu^2)
    (bq : q2=b*ie2*iv^2)
    (bm : uη=ie2*b*iv)
    (am : vξ=ie2*a*iu) :
    (factor*e2*iD*p2*q2)*(uξ*vη*D)=factor*a*uη*iu ∧
    (factor*e2*iD*p2*q2)*(uξ*vη*D)=factor*b*vξ*iv := by
  constructor <;> grind

/-- Four-dimensional area coordinate and the exact coefficient sampled by the
clock. The Wald normalization is c=2F on the same SampledHistory. -/
theorem einstein_clock_weight (P : SampledHistory (K:=R)) (r ir iF half : R)
    (hR : r*ir=1) (hF : P.F*iF=1) (h2 : 2*half=1) :
    (P.F*half*ir)*iF^2=half*ir*iF ∧
      (P.F*half*ir)*iF=P.F*(half*ir)*iF := by
  constructor <;> grind

section RealClock
/-- If two positive measures each have mass delta, lower/upper bounds on their
individual w integrals yield the sharp factor-two comparison. The linear
order belongs to the observed readings, not to assumed field-theoretic laws. -/
theorem exact_clock_bounds (delta lo hi measure1 measure2 B : ℝ)
    (computed : B=measure1+measure2)
    (lo₁ : lo*delta≤measure1) (lo₂ : lo*delta≤measure2)
    (hi₁ : measure1≤hi*delta) (hi₂ : measure2≤hi*delta) :
    2*lo*delta≤B ∧ B≤2*hi*delta := by constructor <;> linarith

/-- Strict finite-load inequality from the exact interval expression and
endpoint-weighted overlap estimates. Neither the linear equality B=D nor its
violation is assumed. Strictness uses the real exponential tangent inequality. -/
theorem einstein_beacon_strict (D Δr Jscaled B : ℝ) (hD : 0<D)
    (readout : B=(D+Jscaled)/2)
    (lower : Δr≤Jscaled) (upper : Jscaled≤1-Real.exp (-D)) :
    (D+Δr)/2≤B ∧ B≤(D+1-Real.exp (-D))/2 ∧
      (D+1-Real.exp (-D))/2<D := by
  have h := Real.add_one_lt_exp (x := -D) (by linarith)
  exact ⟨by linarith,by linarith,by linarith⟩
end RealClock
end SAQG.Sections.Gravity
