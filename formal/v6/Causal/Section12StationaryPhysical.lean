import Causal.Section12UniformMeasuredHessian
import Causal.ActualAllHeightReducedQuadratic
/-! Complete quadratic germ at an arbitrary strict tilted measured table:
unreduced mixed term vanishes by U/V locality, then solve the true action's
stationary coordinate rather than defining its mixed coefficient by hand. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12 Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 520000
def secLift (x y u : ℝ) : NorthLengthVariation :=
  x•chronControl .direct 1+y•chronControl .direct 2+u•northPoleImpulse
def measuredQuad (d : NorthLengthVariation) (c : ℝ) (a : RegisteredOpenHinge→ℝ) (x y u : ℝ) :=
  actualHeightHessian c a d (secLift x y u) (secLift x y u)/2
def selfRow (d : NorthLengthVariation) (c : ℝ) (a : RegisteredOpenHinge→ℝ) (i : Fin 3) :=
  actualHeightHessian c a d (chronControl .direct i) (chronControl .direct i)
def staPole (d : NorthLengthVariation) (c : ℝ) (a : RegisteredOpenHinge→ℝ) (x y : ℝ) :=
  -(srcPoleRow d c a 1*x+srcPoleRow d c a 2*y)/srcPoleRow d c a 0

theorem exact_actual_quad (d : NorthLengthVariation) (C : ClosedBranchAt d) (B : ExteriorBranchAt d)
    (c : ℝ) (a : RegisteredOpenHinge→ℝ) (x y u : ℝ) :
    measuredQuad d c a x y u=(selfRow d c a 1*x^2+selfRow d c a 2*y^2+srcPoleRow d c a 0*u^2)/2+
        srcPoleRow d c a 1*x*u+srcPoleRow d c a 2*y*u := by
  let H := actualHeightHessian c a d
  let i:= chronControl .direct 1;let j:=chronControl .direct 2;let n:=northPoleImpulse
  have Z : H j i=0 := by
    change actualHeightHessian c a d j i=0;rw [actual_height_hessian_reads_directional c a d C B]
    exact exact_actual_direct_raw_mixed_zero d C B c a
  have Z' : H i j=0 := (actual_height_hessian_swap c a d C B i j).trans Z
  have P (k : Fin 3) : H (chronControl .direct k) n=srcPoleRow d c a k := by
    change actualHeightHessian c a d _ _=_;rw [actual_height_hessian_reads_directional c a d C B];rfl
  have T : H n n=srcPoleRow d c a 0 := by simpa only [chron_control_zero] using P 0
  have O : H i n=srcPoleRow d c a 1 := P 1
  have N : H j n=srcPoleRow d c a 2 := P 2
  have O' : H n i=srcPoleRow d c a 1 := (actual_height_hessian_swap c a d C B n i).trans O
  have N' : H n j=srcPoleRow d c a 2 := (actual_height_hessian_swap c a d C B n j).trans N
  change H (x•i+y•j+u•n) (x•i+y•j+u•n)/2=(H i i*x^2+H j j*y^2+_)/2+_+_
  have A (k : NorthLengthVariation) : (x•H i+y•H j+u•H n) k=x*H i k+y*H j k+u*H n k := rfl
  simp only [map_add,map_smul,A,smul_eq_mul,Z,Z',O,N,O',N',T]
  ring

theorem genuine_stationary_solution (d : NorthLengthVariation) (C : ClosedBranchAt d) (B : ExteriorBranchAt d)
    (c : ℝ) (a : RegisteredOpenHinge→ℝ) (n : srcPoleRow d c a 0≠0) (x y u : ℝ) :
    deriv (measuredQuad d c a x y) u=0 ↔ u=staPole d c a x y := by
  let L:=selfRow d c a 1*x^2+selfRow d c a 2*y^2
  let A:=srcPoleRow d c a 0
  let J:=srcPoleRow d c a 1*x;let K:=srcPoleRow d c a 2*y
  have E := funext (exact_actual_quad d C B c a x y)
  rw [E]
  change deriv (fun t=>(L+A*t^2)/2+J*t+K*t) u=0 ↔ u= -(J+K)/A
  have D := (((((hasDerivAt_id u).pow 2).const_mul A).const_add L).div_const 2).add
    ((hasDerivAt_id u).const_mul J)
  have R := (D.add ((hasDerivAt_id u).const_mul K)).deriv
  change deriv (fun t=>(L+A*t^2)/2+J*t+K*t) u=_ at R
  rw [R,eq_div_iff n];norm_num;constructor <;> intro H <;> linarith only [H]

theorem genuine_reduced_mixed (d : NorthLengthVariation) (C : ClosedBranchAt d) (B : ExteriorBranchAt d)
    (c : ℝ) (a : RegisteredOpenHinge→ℝ) (n : srcPoleRow d c a 0≠0) (x y : ℝ) :
    measuredQuad d c a x y (staPole d c a x y)=
      (selfRow d c a 1-(srcPoleRow d c a 1)^2/srcPoleRow d c a 0)*x^2/2+
      (selfRow d c a 2-(srcPoleRow d c a 2)^2/srcPoleRow d c a 0)*y^2/2+
      srcTiltedMixed d c a*x*y := by
  rw [exact_actual_quad d C B]
  unfold staPole srcTiltedMixed;field_simp [n];ring

#print axioms exact_actual_quad
#print axioms genuine_stationary_solution
#print axioms genuine_reduced_mixed
end
end SAQG.Causal.FacetTransport
