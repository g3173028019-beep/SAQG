import Gravity.RegisteredHingeArea
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The exact cotangent coefficient in the finite stationary length
equation. The variable is the actual edge length; the area reads
its squared value together with the other two physical squares. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open RegisteredHingeArea
noncomputable section
set_option maxHeartbeats 800000

def hingeOppositeCosNumerator (x y L : ℝ) : ℝ := (x+y-L^2)/2

def hingeOppositeAngle (x y L : ℝ) : ℝ :=
  Real.arccos (hingeOppositeCosNumerator x y L/Real.sqrt (x*y))

theorem actual_hinge_area_hasDerivAt_opposite_length (x y L : ℝ)
    (h : 0<gramDet ![x,y,L^2]) :
    HasDerivAt (fun l : ℝ=>triangleArea ![x,y,l^2])
      (L/2*(Real.cos (hingeOppositeAngle x y L)/Real.sin (hingeOppositeAngle x y L))) L := by
  let q := hingeOppositeCosNumerator x y L
  let D := x*y-q^2
  have HD : 0<D := by simpa [D,q,hingeOppositeCosNumerator,gramDet] using h
  have P : 0<x*y := by dsimp [D] at HD; nlinarith [sq_nonneg q]
  let N := Real.sqrt (x*y)
  have NP : 0<N := Real.sqrt_pos.2 P
  have N2 : N^2=x*y := Real.sq_sqrt P.le
  have qSq : q^2<N^2 := by rw [N2]; dsimp [D] at HD; linarith
  have Q : -1≤q/N ∧ q/N≤1 := by
    constructor
    · apply (le_div_iff₀ NP).2
      by_contra! H
      nlinarith [sq_nonneg (q+N)]
    · apply (div_le_iff₀ NP).2
      by_contra! H
      nlinarith [sq_nonneg (q-N)]
  have qfrac : 1-(q/N)^2=D/(x*y) := by
    rw [div_pow,N2]
    unfold D
    rw [sub_div,div_self P.ne']
  have sc : Real.sin (hingeOppositeAngle x y L)=Real.sqrt D/N := by
    change Real.sin (Real.arccos (q/N))=_
    rw [Real.sin_arccos,qfrac,Real.sqrt_div HD.le]
  have cc : Real.cos (hingeOppositeAngle x y L)=q/N := Real.cos_arccos Q.1 Q.2
  have cot : Real.cos (hingeOppositeAngle x y L)/Real.sin (hingeOppositeAngle x y L)=q/Real.sqrt D := by
    rw [cc,sc]
    field_simp [NP.ne', (Real.sqrt_pos.2 HD).ne']
  have hq : HasDerivAt (hingeOppositeCosNumerator x y) (-L) L := by
    convert (((hasDerivAt_const L (x+y)).sub ((hasDerivAt_id L).pow 2)).div_const 2) using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat,show 2-1=1 by decide,pow_one,mul_one,zero_sub]
      ring
  have G : HasDerivAt (fun l=>x*y-(hingeOppositeCosNumerator x y l)^2) (2*q*L) L := by
    convert (hasDerivAt_const L (x*y)).sub (hq.pow 2) using 1
    norm_num [q]
  have H : HasDerivAt (fun l=>Real.sqrt (x*y-(hingeOppositeCosNumerator x y l)^2)/2)
      ((1/(2*Real.sqrt D))*(2*q*L)/2) L := by
    exact ((Real.hasDerivAt_sqrt HD.ne').comp L G).div_const 2
  have Eq : (fun l : ℝ=>triangleArea ![x,y,l^2])=
      fun l=>Real.sqrt (x*y-(hingeOppositeCosNumerator x y l)^2)/2 := by
    funext l
    simp [triangleArea,gramDet,hingeOppositeCosNumerator]
  rw [Eq,cot]
  convert H using 1
  ring

#print axioms actual_hinge_area_hasDerivAt_opposite_length
end
end SAQG.Sections.Gravity.ReggeInterpolation
