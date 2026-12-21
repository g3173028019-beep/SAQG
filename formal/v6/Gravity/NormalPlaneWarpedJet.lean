import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual pointwise two-null warped metric of §§28–29.
The screen is in its own orthonormal normal coordinates at the point.
Its second derivatives remain free. Neither its curvature nor the spacetime
Christoffel or Ricci components are put in as hypotheses. -/
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
namespace SAQG.Full.Gravity.Section29
abbrev I4 := Fin 4

structure WarpJet where
  E : ℝ
  r : ℝ
  su : ℝ
  sv : ℝ
  suu : ℝ
  suv : ℝ
  svv : ℝ
  ru : ℝ
  rv : ℝ
  ruu : ℝ
  ruv : ℝ
  rvv : ℝ
  gx11 : ℝ
  gxy11 : ℝ
  gy11 : ℝ
  gx12 : ℝ
  gxy12 : ℝ
  gy12 : ℝ
  gx22 : ℝ
  gxy22 : ℝ
  gy22 : ℝ

def s4 (f : I4 → ℝ) : ℝ := f 0+f 1+f 2+f 3

def screen (i : I4) : Prop := i=2 ∨ i=3
instance (i : I4) : Decidable (screen i) := inferInstanceAs (Decidable (i=2 ∨ i=3))
def nondiag (i j : I4) : Prop := (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)
instance (i j : I4) : Decidable (nondiag i j) :=
  inferInstanceAs (Decidable ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)))
def deltaS (i j : I4) : ℝ := if screen i ∧ i=j then 1 else 0

def g (D : WarpJet) (i j : I4) : ℝ :=
  if nondiag i j then -D.E else D.r*deltaS i j

def gi (D : WarpJet) (i j : I4) : ℝ :=
  if nondiag i j then -(D.E)⁻¹ else (D.r)⁻¹*deltaS i j

def dsigma (D : WarpJet) (k : I4) : ℝ := if k=0 then D.su else if k=1 then D.sv else 0

def d2sigma (D : WarpJet) (l k : I4) : ℝ :=
  if l=0 ∧ k=0 then D.suu else if nondiag l k then D.suv
  else if l=1 ∧ k=1 then D.svv else 0

def dr (D : WarpJet) (k : I4) : ℝ := if k=0 then D.ru else if k=1 then D.rv else 0

def d2r (D : WarpJet) (l k : I4) : ℝ :=
  if l=0 ∧ k=0 then D.ruu else if nondiag l k then D.ruv
  else if l=1 ∧ k=1 then D.rvv else 0

def d2gamma (D : WarpJet) (l k i j : I4) : ℝ :=
  if screen l ∧ screen k ∧ screen i ∧ screen j then
    if i=2 ∧ j=2 then (if l=k then if l=2 then D.gx11 else D.gy11 else D.gxy11)
    else if i=3 ∧ j=3 then (if l=k then if l=2 then D.gx22 else D.gy22 else D.gxy22)
    else (if l=k then if l=2 then D.gx12 else D.gy12 else D.gxy12)
  else 0

def screenK (D : WarpJet) : ℝ := D.gxy12-(D.gy11+D.gx22)/2

def dg (D : WarpJet) (k i j : I4) : ℝ :=
  if nondiag i j then -2*D.E*dsigma D k else dr D k*deltaS i j

def d2g (D : WarpJet) (l k i j : I4) : ℝ :=
  if nondiag i j then -2*D.E*(d2sigma D l k+2*dsigma D l*dsigma D k)
  else d2r D l k*deltaS i j+D.r*d2gamma D l k i j

def dinv (D : WarpJet) (l a b : I4) : ℝ :=
  -s4 (fun c => s4 (fun d => gi D a c*dg D l c d*gi D d b))

def conn (D : WarpJet) (a i j : I4) : ℝ :=
  s4 (fun k => gi D a k*(dg D i j k+dg D j i k-dg D k i j))/2

def dconn (D : WarpJet) (l a i j : I4) : ℝ :=
  s4 (fun k => dinv D l a k*(dg D i j k+dg D j i k-dg D k i j)
    +gi D a k*(d2g D l i j k+d2g D l j i k-d2g D l k i j))/2

def ricci (D : WarpJet) (i j : I4) : ℝ :=
  s4 (fun a => dconn D a a i j-dconn D j a i a
    +s4 (fun b => conn D a a b*conn D b i j-conn D a j b*conn D b i a))

local macro "expandWarp" : tactic =>
  `(tactic| (simp [ricci,dconn,conn,dinv,g,gi,dg,d2g,dsigma,d2sigma,dr,d2r,d2gamma,screenK,s4,screen,nondiag,deltaS] <;> norm_num))

theorem warp_inverse (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) (i j : I4) :
    s4 (fun k => g D i k*gi D k j) = if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> expandWarp <;> field_simp [hE,hr]

theorem no_transverse_acceleration (D : WarpJet) (i j k : I4)
    (hi : screen i) (hj : ¬ screen j) (hk : ¬ screen k) : conn D i j k=0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [screen] at hi hj hk <;> expandWarp


set_option maxHeartbeats 1200000 in
theorem warp_ricci_uu (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 0 0=-(D.ruu-2*D.su*D.ru)/D.r+D.ru^2/(2*D.r^2) := by
  expandWarp
  <;> field_simp [hE,hr]
  <;> ring

set_option maxHeartbeats 1200000 in
theorem warp_ricci_uv (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 0 1=-2*D.suv-D.ruv/D.r+D.ru*D.rv/(2*D.r^2) := by
  expandWarp
  <;> field_simp [hE,hr]
  <;> ring

set_option maxHeartbeats 1200000 in
theorem warp_ricci_ux (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 0 2=0 := by
  expandWarp

set_option maxHeartbeats 1200000 in
theorem warp_ricci_uy (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 0 3=0 := by
  expandWarp

set_option maxHeartbeats 1200000 in
theorem warp_ricci_vu (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 1 0=-2*D.suv-D.ruv/D.r+D.ru*D.rv/(2*D.r^2) := by
  expandWarp
  <;> field_simp [hE,hr]
  <;> ring

set_option maxHeartbeats 1200000 in
theorem warp_ricci_vv (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 1 1=-(D.rvv-2*D.sv*D.rv)/D.r+D.rv^2/(2*D.r^2) := by
  expandWarp
  <;> field_simp [hE,hr]
  <;> ring

set_option maxHeartbeats 1200000 in
theorem warp_ricci_vx (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 1 2=0 := by
  expandWarp

set_option maxHeartbeats 1200000 in
theorem warp_ricci_vy (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 1 3=0 := by
  expandWarp

set_option maxHeartbeats 1200000 in
theorem warp_ricci_xx (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 2 2=(screenK D+D.ruv/D.E)*deltaS 2 2 := by
  expandWarp
  <;> field_simp [hE,hr]
  <;> ring

set_option maxHeartbeats 1200000 in
theorem warp_ricci_xy (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 2 3=(screenK D+D.ruv/D.E)*deltaS 2 3 := by
  expandWarp

set_option maxHeartbeats 1200000 in
theorem warp_ricci_yy (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 3 3=(screenK D+D.ruv/D.E)*deltaS 3 3 := by
  expandWarp
  <;> field_simp [hE,hr]
  <;> ring

set_option maxHeartbeats 1200000 in
theorem warp_ricci_xu (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 2 0=0 := by
  expandWarp

set_option maxHeartbeats 1200000 in
theorem warp_ricci_yu (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 3 0=0 := by
  expandWarp

set_option maxHeartbeats 1200000 in
theorem warp_ricci_xv (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 2 1=0 := by
  expandWarp

set_option maxHeartbeats 1200000 in
theorem warp_ricci_yv (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 3 1=0 := by
  expandWarp

set_option maxHeartbeats 1200000 in
theorem warp_ricci_yx (D : WarpJet) (hE : D.E ≠ 0) (hr : D.r ≠ 0) :
    ricci D 3 2=0 := by
  expandWarp

#print axioms warp_inverse
#print axioms no_transverse_acceleration
#print axioms warp_ricci_uu
#print axioms warp_ricci_uv
#print axioms warp_ricci_ux
#print axioms warp_ricci_uy
#print axioms warp_ricci_vu
#print axioms warp_ricci_vv
#print axioms warp_ricci_vx
#print axioms warp_ricci_vy
#print axioms warp_ricci_xx
#print axioms warp_ricci_xy
#print axioms warp_ricci_yy

#print axioms warp_ricci_xu

#print axioms warp_ricci_yu

#print axioms warp_ricci_xv

#print axioms warp_ricci_yv

#print axioms warp_ricci_yx
end SAQG.Full.Gravity.Section29
