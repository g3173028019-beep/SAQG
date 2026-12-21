import Causal.BoundaryAllHinges
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! The actual six simplex orientations, their induced internal facet
signs, and the local Lorentzian conormal derivative sign; no claim of
coherent differentiable ambient realizations for arbitrary length data. -/
namespace SAQG.Causal
open Matrix
open scoped BigOperators
noncomputable section

def polarOrientation (c : Bool) : ℤ := if c then 1 else -1
def equatorOrientation (missing : Fin 3) : ℤ := if missing=1 then -1 else 1
def cellOrientation (c : Bool) (m : Fin 3) : ℤ := polarOrientation c*equatorOrientation m

def equatorXY (R : ℝ) (e : Link) : ℝ×ℝ :=
  match e with
  | .E₁ => (R,0)
  | .E₂ => (-R/2,√3*R/2)
  | .E₃ => (-R/2,-(√3*R/2))
  | _ => (0,0)

/-- Actual spatial triple [pole, first retained equator, second retained equator]. -/
def shellSpatialMatrix (R : ℝ) (c : Bool) (m : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let e := ShellEdge.equatorial m
  let l := equatorXY R e.first
  let r := equatorXY R e.second
  !![0,l.1,r.1; 0,l.2,r.2; (polarOrientation c : ℝ)*R,0,0]

theorem shell_oriented_spatial_volume (R : ℝ) (c : Bool) (m : Fin 3) :
    (shellSpatialMatrix R c m).det = (cellOrientation c m : ℝ)*(√3*R^3/2) := by
  cases c <;> fin_cases m <;>
    simp [shellSpatialMatrix,det_fin_three,ShellEdge.first,ShellEdge.second,
      equatorXY,cellOrientation,equatorOrientation,polarOrientation] <;> ring

/-- Actual four-dimensional displacement columns from xT are
[new−old,pole−old,retained₁−old,retained₂−old]. -/
def tentCellMatrix (R x y : ℝ) (c : Bool) (m : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  let e := ShellEdge.equatorial m
  let l := equatorXY R e.first
  let r := equatorXY R e.second
  !![y-x,-x,-x,-x; 0,0,l.1,r.1; 0,0,l.2,r.2; 0,(polarOrientation c : ℝ)*R,0,0]

theorem tent_cell_oriented_four_volume (R x y : ℝ) (c : Bool) (m : Fin 3) :
    (tentCellMatrix R x y c m).det = (y-x)*(cellOrientation c m : ℝ)*(√3*R^3/2) := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  have hm : (tentCellMatrix R x y c m).submatrix (Fin.succAbove (0 : Fin 4))
      Fin.succ = shellSpatialMatrix R c m := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [hm]
  change (1*(y-x)*(shellSpatialMatrix R c m).det+(-1)^1*0*_+(-1)^2*0*_+(-1)^3*0*_) = _
  simp only [one_mul,mul_zero,zero_mul,add_zero,shell_oriented_spatial_volume]
  ring

/-- Boundary sign from deleting one of the shell vertices in the ordered
simplex. The two tips occupy 0 and 1; pole, first equator, and second equator
occupy 2, 3 and 4. All tetrahedra keeping both tips are interior. -/
def deletedShellSign (m : Fin 3) (e : Link) : ℤ :=
  if e=ShellEdge.first (.equatorial m) then -1 else 1

def orientedInnerFacetCoeff (e : ShellEdge) (c : Bool) (m : Fin 3) : ℤ :=
  if e.vertices ⊆ shellFace c m then cellOrientation c m * deletedShellSign m (e.third c m) else 0

theorem two_actual_induced_inner_facet_signs_cancel (e : ShellEdge) :
    (∑ c : Bool, ∑ m : Fin 3, orientedInnerFacetCoeff e c m)=0 := by
  cases e <;> rename_i i <;> revert i <;> decide

def oldFaceInducedSign (c : Bool) (m : Fin 3) : ℤ := -cellOrientation c m
def newFaceInducedSign (c : Bool) (m : Fin 3) : ℤ := cellOrientation c m

theorem matching_old_and_new_face_signs_cancel (c : Bool) (m : Fin 3) :
    oldFaceInducedSign c m+newFaceInducedSign c m=0 := by simp [oldFaceInducedSign,newFaceInducedSign]

/-! In a marked normal plane the interior is to the left of its first
ray and to the right of its second ray. The future test vector is (1,0).
Every normal here is future unit; the ray side tells which unit conormal
points toward the hinge. -/
def futureBoundarySign (first : Bool) (r : ℝ×ℝ) : ℝ :=
  if (if first then orientedDet r (1,0)<0 else 0<orientedDet r (1,0)) then 1 else -1

def towardHingeConormal (s b : ℝ) : ℝ×ℝ :=
  (-s*Real.sinh b,-s*Real.cosh b)

def normalVelocity (b db : ℝ) : ℝ×ℝ :=
  (db*Real.sinh b,db*Real.cosh b)

theorem normal_velocity_realized {β : ℝ→ℝ} {t db : ℝ} (D : HasDerivAt β db t) :
    HasDerivAt (fun s => (unitNormal (β s)).1) (normalVelocity (β t) db).1 t ∧
    HasDerivAt (fun s => (unitNormal (β s)).2) (normalVelocity (β t) db).2 t := by
  exact ⟨by simpa only [unitNormal,normalVelocity,mul_comm] using D.cosh,
    by simpa only [unitNormal,normalVelocity,mul_comm] using D.sinh⟩

theorem conormal_velocity_pairing (s b db : ℝ) :
    lorentzDot (towardHingeConormal s b) (normalVelocity b db) = -s*db := by
  have h := Real.cosh_sq_sub_sinh_sq b
  unfold lorentzDot towardHingeConormal normalVelocity
  linear_combination -s*db*h

private theorem one_square_cases {s : ℝ} (h : s^2=1) : s=1 ∨ s=(-1) := by
  have hm : (s-1)*(s+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hm with h₁ | h₂
  · exact Or.inl (sub_eq_zero.mp h₁)
  · exact Or.inr (by linarith)

theorem first_ray_future_boundary_sign (r s b : ℝ) (hr : 0<r) (hs : s^2=1) :
    futureBoundarySign true (spacelikeRay r s b)=s := by
  have hp := mul_pos hr (Real.cosh_pos b)
  rcases one_square_cases hs with rfl | rfl <;>
    simp [futureBoundarySign, spacelikeRay, orientedDet, hp, not_lt_of_ge hp.le]

theorem second_ray_future_boundary_sign (r s b : ℝ) (hr : 0<r) (hs : s^2=1) :
    futureBoundarySign false (spacelikeRay r s b)=-s := by
  have hp := mul_pos hr (Real.cosh_pos b)
  rcases one_square_cases hs with rfl | rfl <;>
    simp [futureBoundarySign, spacelikeRay, orientedDet, hp, not_lt_of_ge hp.le]

/-- The signed conormal formula of main.tex 2042–51, verified in the
developed common normal-plane chart. The first and second arguments are
the positively ordered rays of the wedge. -/
theorem conormal_sign_exact_rapidities (r₁ r₂ s₁ s₂ b₁ b₂ d₁ d₂ : ℝ)
    (hr₁ : 0<r₁) (hr₂ : 0<r₂) (hs₁ : s₁^2=1) (hs₂ : s₂^2=1) :
    futureBoundarySign true (spacelikeRay r₁ s₁ b₁) *
      lorentzDot (towardHingeConormal s₁ b₁) (normalVelocity b₁ d₁) +
    futureBoundarySign false (spacelikeRay r₂ s₂ b₂) *
      lorentzDot (towardHingeConormal s₂ b₂) (normalVelocity b₂ d₂) = d₂-d₁ := by
  rw [first_ray_future_boundary_sign r₁ s₁ b₁ hr₁ hs₁,
    second_ray_future_boundary_sign r₂ s₂ b₂ hr₂ hs₂,
    conormal_velocity_pairing,conormal_velocity_pairing]
  linear_combination -d₁*hs₁+d₂*hs₂

theorem differentiated_oriented_normal_turn {b₁ b₂ : ℝ→ℝ} {t d₁ d₂ r₁ r₂ s₁ s₂ : ℝ}
    (h₁ : HasDerivAt b₁ d₁ t) (h₂ : HasDerivAt b₂ d₂ t)
    (hr₁ : 0<r₁) (hr₂ : 0<r₂) (hs₁ : s₁^2=1) (hs₂ : s₂^2=1) :
    HasDerivAt (fun p => anchoredRapidity (b₁ p) (b₂ p))
      (futureBoundarySign true (spacelikeRay r₁ s₁ (b₁ t)) *
        lorentzDot (towardHingeConormal s₁ (b₁ t)) (normalVelocity (b₁ t) d₁) +
       futureBoundarySign false (spacelikeRay r₂ s₂ (b₂ t)) *
        lorentzDot (towardHingeConormal s₂ (b₂ t)) (normalVelocity (b₂ t) d₂)) t := by
  rw [conormal_sign_exact_rapidities r₁ r₂ s₁ s₂ (b₁ t) (b₂ t) d₁ d₂ hr₁ hr₂ hs₁ hs₂]
  have e : (fun p => anchoredRapidity (b₁ p) (b₂ p)) = b₂-b₁ := by
    funext p
    exact anchored_rapidity_formula (b₁ p) (b₂ p)
  rw [e]
  exact h₂.sub h₁


theorem actual_cell_orientation_is_positive (R x y : ℝ) (c : Bool) (m : Fin 3)
    (hr : 0<R) (hxy : x<y) :
    0 < (cellOrientation c m : ℝ)*(tentCellMatrix R x y c m).det := by
  have hh : ((cellOrientation c m : ℝ))^2=1 := by
    cases c <;> fin_cases m <;> norm_num [cellOrientation,equatorOrientation,polarOrientation]
  have h : 0 < (y-x)*(√(3:ℝ)*R^3/2) := by positivity
  rw [tent_cell_oriented_four_volume]
  have e : (cellOrientation c m : ℝ)*((y-x)*(cellOrientation c m : ℝ)*(√(3:ℝ)*R^3/2)) =
      ((cellOrientation c m : ℝ))^2*((y-x)*(√(3:ℝ)*R^3/2)) := by ring
  rw [e,hh,one_mul]
  exact h

/-- An arbitrary moving adapted boost cancels from a rapidity difference
in the common plane; transverse normal-frame derivatives have no
conormal contraction. -/
theorem moving_common_axes_cancel (a b k : ℝ) :
    anchoredRapidity (a-k) (b-k) = anchoredRapidity a b := by
  simp only [anchored_rapidity_formula]
  ring

def normalPlanePairing4 (M N : ℝ×ℝ×ℝ×ℝ) : ℝ :=
  -M.1*N.1+M.2.1*N.2.1+M.2.2.1*N.2.2.1+M.2.2.2*N.2.2.2

theorem transverse_velocity_has_no_conormal_pairing (s b db x y : ℝ) :
    normalPlanePairing4 ((towardHingeConormal s b).1,(towardHingeConormal s b).2,0,0)
      ((normalVelocity b db).1,(normalVelocity b db).2,x,y) = -s*db := by
  simp only [normalPlanePairing4,zero_mul,add_zero]
  exact conormal_velocity_pairing s b db

#print axioms tent_cell_oriented_four_volume
#print axioms two_actual_induced_inner_facet_signs_cancel
#print axioms differentiated_oriented_normal_turn

end
end SAQG.Causal

