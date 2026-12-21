import SAQG.CutGluing
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Exact algebraic divided difference of the source's measured
height interval, before compact derivative or partition estimates. -/
namespace SAQG.Causal
open SAQG.Sixth.CutGluing
noncomputable section
set_option maxHeartbeats 240000

theorem exact_source_three_cut_defect_factor {C a E Z x b y : ℝ}
    (hx : 0<x) (hb : 0<b) (hy : 0<y) (ha : 0<a) (hE : 0<E) :
    rawInterval C a E Z x b+rawInterval C a E Z b y-rawInterval C a E Z x y =
      C*a^2*(b-x)*(y-b)*(y-x)*defectWeight E Z (a*x*b) (a*b*y) (a*x*y)/
        ((E+a*x*b)^2*(E+a*b*y)^2*(E+a*x*y)^2) := by
  have H1 : 0<E+a*x*b := add_pos hE (mul_pos (mul_pos ha hx) hb)
  have H2 : 0<E+a*b*y := add_pos hE (mul_pos (mul_pos ha hb) hy)
  have H3 : 0<E+a*x*y := add_pos hE (mul_pos (mul_pos ha hx) hy)
  have H1 : 0<E+a*x*b := add_pos hE (mul_pos (mul_pos ha hx) hb)
  have H2 : 0<E+a*b*y := add_pos hE (mul_pos (mul_pos ha hb) hy)
  have H3 : 0<E+a*x*y := add_pos hE (mul_pos (mul_pos ha hx) hy)
  let A1 := (E+a*x*b)^2
  let A2 := (E+a*b*y)^2
  let A3 := (E+a*x*y)^2
  let N1 := C*(b-x)*(2*E+Z+3*a*x*b)
  let N2 := C*(y-b)*(2*E+Z+3*a*b*y)
  let N3 := C*(y-x)*(2*E+Z+3*a*x*y)
  let Q := C*a^2*(b-x)*(y-b)*(y-x)*defectWeight E Z (a*x*b) (a*b*y) (a*x*y)
  have P1 : A1≠0 := pow_ne_zero _ H1.ne'
  have P2 : A2≠0 := pow_ne_zero _ H2.ne'
  have P3 : A3≠0 := pow_ne_zero _ H3.ne'
  have Fr : rawInterval C a E Z x b+rawInterval C a E Z b y-rawInterval C a E Z x y =
      (N1*(y*A2*A3)+N2*(x*A1*A3)-N3*(b*A1*A2))/(x*b*y*A1*A2*A3) := by
    change N1/(x*b*A1)+N2/(b*y*A2)-N3/(x*y*A3)=_
    field_simp [hx.ne',hb.ne',hy.ne',P1,P2,P3]
  have Num : N1*(y*A2*A3)+N2*(x*A1*A3)-N3*(b*A1*A2)=x*b*y*Q := by
    unfold A1 A2 A3 N1 N2 N3 Q defectWeight
    ring
  rw [Fr,Num,show x*b*y*A1*A2*A3=(x*b*y)*(A1*A2*A3) by ring]
  exact mul_div_mul_left Q (A1*A2*A3) (mul_ne_zero (mul_ne_zero hx.ne' hb.ne') hy.ne')

#print axioms exact_source_three_cut_defect_factor
end
end SAQG.Causal
