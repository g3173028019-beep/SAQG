import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! RECOVERY DRAFT. Literal retained product-screen metric and connection
API, with rewritten real coordinate differentiation and sparse connection
proof attempts. No byte equality or fresh compilation is claimed. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace SAQG.Full.Gravity.ProductScreen

structure Point where
  u : ℝ
  r : ℝ
  x : ℝ
  y : ℝ

def Point.xy (p : Point) : ℝ×ℝ := (p.x,p.y)

def shift (p : Point) (i : Fin 4) (t : ℝ) : Point :=
  if i=0 then ⟨p.u+t,p.r,p.x,p.y⟩
  else if i=1 then ⟨p.u,p.r+t,p.x,p.y⟩
  else if i=2 then ⟨p.u,p.r,p.x+t,p.y⟩
  else ⟨p.u,p.r,p.x,p.y+t⟩

def shiftScreen (p : ℝ×ℝ) (i : Fin 2) (t : ℝ) : ℝ×ℝ :=
  if i=0 then (p.1+t,p.2) else (p.1,p.2+t)

def coordDeriv (f : Point→ℝ) (p : Point) (i : Fin 4) : ℝ :=
  deriv (fun t=>f (shift p i t)) 0

def partialScreen (f : (ℝ×ℝ)→ℝ) (p : ℝ×ℝ) (i : Fin 2) : ℝ :=
  deriv (fun t=>f (shiftScreen p i t)) 0

def screenIndex (i : Fin 4) : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩
def liftIndex (i : Fin 2) : Fin 4 := ⟨i.val+2,by omega⟩

abbrev SIndices := Fin 2
abbrev Indices := Fin 4

def s2 (f : SIndices→ℝ) : ℝ := f 0+f 1
def s4 (f : Indices→ℝ) : ℝ := f 0+(f 1+(f 2+f 3))

structure Fields where
  A : ℝ → ℝ
  A_pos : ∀ u, 0 < A u
  A_smooth : ContDiff ℝ 2 A
  H : ℝ → (ℝ×ℝ) → ℝ
  h : (ℝ×ℝ) → SIndices → SIndices → ℝ
  hi : (ℝ×ℝ) → SIndices → SIndices → ℝ
  h_sym : ∀ x i j, h x i j=h x j i
  hi_sym : ∀ x i j, hi x i j=hi x j i
  inv_right : ∀ x i j, ∑ k, h x i k*hi x k j=if i=j then 1 else 0
  h_smooth : ∀ x d i j, ContDiff ℝ 2 (fun t => h (shiftScreen x d t) i j)
  hi_smooth : ∀ x d i j, ContDiff ℝ 1 (fun t => hi (shiftScreen x d t) i j)
  H_smooth : ∀ p d, ContDiff ℝ 2 (fun t => H (shift p d t).u (shift p d t).xy)

def height (D : Fields) (p : Point) : ℝ := D.H p.u p.xy

def metric (D : Fields) (p : Point) (i j : Indices) : ℝ :=
  if i=0 ∧ j=0 then height D p
  else if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then -1
  else if (2 : ℕ) ≤ i.val ∧ (2 : ℕ) ≤ j.val then D.A p.u ^2*D.h p.xy (screenIndex i) (screenIndex j)
  else 0

def invSquare (a : ℝ) : ℝ := (a^2)⁻¹

def inverse (D : Fields) (p : Point) (i j : Indices) : ℝ :=
  if i=1 ∧ j=1 then -height D p
  else if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then -1
  else if (2 : ℕ) ≤ i.val ∧ (2 : ℕ) ≤ j.val then invSquare (D.A p.u)*D.hi p.xy (screenIndex i) (screenIndex j)
  else 0

def dA (D : Fields) (p : Point) : ℝ := deriv D.A p.u

def dH (D : Fields) (p : Point) (i : Indices) : ℝ := coordDeriv (height D) p i

def dh (D : Fields) (p : Point) (d i j : SIndices) : ℝ :=
  partialScreen (fun q => D.h q i j) p.xy d

def alpha (D : Fields) (p : Point) : ℝ := dA D p/D.A p.u

theorem shift_zero (p : Point) (i : Indices) : shift p i 0=p := by
  rcases p with ⟨u,r,x,y⟩
  fin_cases i <;> simp [shift,Fin.ext_iff]

theorem coordDeriv_const (c : ℝ) (p : Point) (i : Indices) :
    coordDeriv (fun _=>c) p i=0 := by simp [coordDeriv,deriv_const]

theorem height_r_const (D : Fields) (p : Point) : dH D p 1=0 := by
  simp [dH,coordDeriv,height,shift,Point.xy,Fin.ext_iff]

def gammaBar (D : Fields) (p : Point) (k i j : SIndices) : ℝ :=
  (1/2:ℝ)*s2 fun l => D.hi p.xy k l*(dh D p i l j+dh D p j l i-dh D p l i j)

def gradH (D : Fields) (p : Point) (k : SIndices) : ℝ :=
  s2 fun j => D.hi p.xy k j*dH D p (liftIndex j)

def conn (D : Fields) (p : Point) (k i j : Indices) : ℝ :=
  if k=1 then
    if i=0 ∧ j=0 then -dH D p 0/2
    else if i=0 ∧ (2 : ℕ) ≤ j.val then -dH D p j/2
    else if j=0 ∧ (2 : ℕ) ≤ i.val then -dH D p i/2
    else if (2 : ℕ) ≤ i.val ∧ (2 : ℕ) ≤ j.val then D.A p.u*dA D p * D.h p.xy (screenIndex i) (screenIndex j)
    else 0
  else if (2 : ℕ) ≤ k.val then
    if i=0 ∧ j=0 then -invSquare (D.A p.u)*gradH D p (screenIndex k)/2
    else if i=0 ∧ (2 : ℕ) ≤ j.val ∧ k=j then alpha D p
    else if j=0 ∧ (2 : ℕ) ≤ i.val ∧ k=i then alpha D p
    else if (2 : ℕ) ≤ i.val ∧ (2 : ℕ) ≤ j.val then gammaBar D p (screenIndex k) (screenIndex i) (screenIndex j)
    else 0
  else 0

def christoffel (D : Fields) (p : Point) (k i j : Indices) : ℝ :=
  (1/2:ℝ)*s4 (fun l=>inverse D p k l*
    (coordDeriv (fun q=>metric D q l j) p i+coordDeriv (fun q=>metric D q l i) p j-
      coordDeriv (fun q=>metric D q i j) p l))

theorem actual_metric_screen_jet_u (D : Fields) (p : Point) (i j : SIndices) :
    coordDeriv (fun q=>(D.A q.u)^2*D.h q.xy i j) p 0=
      2*D.A p.u*dA D p*D.h p.xy i j := by
  have hA := ((D.A_smooth.differentiable (by decide) p.u).hasDerivAt)
  have hA₀ : HasDerivAt D.A (deriv D.A p.u) (p.u+0) := by simpa using hA
  have h := ((HasDerivAt.comp_const_add p.u 0 hA₀).pow 2).mul_const (D.h p.xy i j)
  simpa [coordDeriv,shift,Point.xy,dA] using h.deriv

theorem actual_metric_screen_jet_space (D : Fields) (p : Point) (i j d : SIndices) :
    coordDeriv (fun q=>(D.A q.u)^2*D.h q.xy i j) p (liftIndex d)=
      (D.A p.u)^2*dh D p d i j := by
  have h := ((D.h_smooth p.xy d i j).differentiable (by decide) 0).hasDerivAt
  have he : (fun t=>(D.A (shift p (liftIndex d) t).u)^2*
      D.h (shift p (liftIndex d) t).xy i j)=
      (fun t=>(D.A p.u)^2*D.h (shiftScreen p.xy d t) i j) := by
    funext t
    fin_cases d <;> simp [shift,shiftScreen,liftIndex,Point.xy,Fin.ext_iff]
  unfold coordDeriv
  rw [he]
  exact (h.const_mul ((D.A p.u)^2)).deriv

theorem actual_metric_screen_jet_r (D : Fields) (p : Point) (i j : SIndices) :
    coordDeriv (fun q=>(D.A q.u)^2*D.h q.xy i j) p 1=0 := by
  simp [coordDeriv,shift,Point.xy,Fin.ext_iff]

private theorem classify_four : ∀ k : Indices,k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide

theorem actual_warped_connection (D : Fields) (p : Point) (k i j : Indices) :
    christoffel D p k i j=conn D p k i j := by
  have hA := (D.A_pos p.u).ne'
  have hX := D.inv_right p.xy 0 0
  have hY := D.inv_right p.xy 0 1
  have hZ := D.inv_right p.xy 1 0
  have hW := D.inv_right p.xy 1 1
  simp only [Fin.sum_univ_two] at hX hY hZ hW
  norm_num [Fin.ext_iff] at hX hY hZ hW
  have hs := D.h_sym p.xy 1 0
  have hsi := D.hi_sym p.xy 1 0
  simp only [hs,hsi] at hX hY hZ hW
  have hr : coordDeriv (fun q=>height D q) p 1=0 := height_r_const D p
  have h2 : liftIndex (0:SIndices)=(2:Indices) := by decide
  have h3 : liftIndex (1:SIndices)=(3:Indices) := by decide
  have hj2 (l m : SIndices) := h2 ▸ actual_metric_screen_jet_space D p l m 0
  have hj3 (l m : SIndices) := h3 ▸ actual_metric_screen_jet_space D p l m 1
  rcases classify_four k with rfl|rfl|rfl|rfl <;>
  rcases classify_four i with rfl|rfl|rfl|rfl <;>
  rcases classify_four j with rfl|rfl|rfl|rfl <;>
    simp [christoffel,conn,inverse,metric,s4,s2,screenIndex,gradH,gammaBar,alpha,
      invSquare,h2,h3,hj2,hj3,actual_metric_screen_jet_u,actual_metric_screen_jet_r,
      coordDeriv_const,dH,hr,hs,hsi,Fin.ext_iff] <;>
    (try field_simp [hA]) <;>
    first
    | solve | linear_combination (dA D p) * hX
    | solve | linear_combination (2 * dA D p) * hY
    | solve | linear_combination (2 * dA D p) * hZ
    | solve | linear_combination (dA D p) * hW
    | ring

theorem parallel_null_coordinate (D : Fields) (p : Point) (k j : Indices) :
    christoffel D p k j 1=0 := by
  rw [actual_warped_connection]
  rcases classify_four k with rfl|rfl|rfl|rfl <;>
    rcases classify_four j with rfl|rfl|rfl|rfl <;> simp [conn,Fin.ext_iff]

theorem zero_upper_u_connection (D : Fields) (p : Point) (i j : Indices) :
    christoffel D p 0 i j=0 := by
  rw [actual_warped_connection]
  simp [conn,Fin.ext_iff]

#print axioms actual_metric_screen_jet_u
#print axioms actual_metric_screen_jet_space
#print axioms actual_warped_connection
#print axioms parallel_null_coordinate
end SAQG.Full.Gravity.ProductScreen
