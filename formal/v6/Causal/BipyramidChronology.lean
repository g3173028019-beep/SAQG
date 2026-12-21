import Causal.OrientedTentBranch
import Causal.Chronology
import Mathlib.Tactic

/-! The actual support normals and no-cycle order of the six-cell
bipyramid, TeX 3450–3461. The clock is the derivative of the face
functional along the chosen spatial direction, not a particle time. -/
namespace SAQG.Causal
open scoped Topology BigOperators
noncomputable section

def supportNumerator (c : Bool) (m : Fin 3) (r : ℝ×ℝ×ℝ) : ℝ :=
  let n := equatorXY 1 (equatorialVertex m)
  show ℝ from (-2)*(n.1*r.1+n.2*r.2.1)+(polarOrientation c : ℝ)*r.2.2

def shellPointXYZ (R : ℝ) (i : Link) : ℝ×ℝ×ℝ :=
  let q := equatorXY R i
  (q.1,q.2,if i=.U then R else if i=.V then -R else 0)

theorem bipyramid_support_plane_table (R : ℝ) (c : Bool) (m : Fin 3) (i : Link) :
    supportNumerator c m (shellPointXYZ R i) =
      if i∈shellFace c m then R else if i=equatorialVertex m then -2*R else -R := by
  have hs : (√(3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  cases c <;> fin_cases m <;> cases i <;>
    simp [supportNumerator,shellPointXYZ,equatorXY,equatorialVertex,shellFace,polarOrientation] <;>
    nlinarith [congrArg (fun q : ℝ => R*q) hs]

theorem all_shell_vertices_support (R : ℝ) (hr : 0<R) (c : Bool) (m : Fin 3) (i : Link) :
    supportNumerator c m (shellPointXYZ R i) ≤ R := by
  rw [bipyramid_support_plane_table]
  split
  · exact le_rfl
  · split <;> linarith

theorem only_face_vertices_on_support (R : ℝ) (hr : 0<R) (c : Bool) (m : Fin 3) (i : Link) :
    supportNumerator c m (shellPointXYZ R i)=R ↔ i∈shellFace c m := by
  rw [bipyramid_support_plane_table]
  constructor
  · intro e
    by_contra h
    rw [ite_eq_right h] at e
    by_cases he : i=equatorialVertex m
    · rw [ite_eq_left he] at e
      linarith
    · rw [ite_eq_right he] at e
      linarith
  · intro h
    rw [ite_eq_left h]

def directionPoint (r b : ℝ×ℝ×ℝ) (s : ℝ) : ℝ×ℝ×ℝ :=
  (r.1+s*b.1,r.2.1+s*b.2.1,r.2.2+s*b.2.2)

theorem linear_support_along (c : Bool) (m : Fin 3) (r b : ℝ×ℝ×ℝ) (s : ℝ) :
    supportNumerator c m (directionPoint r b s) =
      supportNumerator c m r+s*supportNumerator c m b := by
  simp only [supportNumerator,directionPoint]
  ring

def supportClock (b : ℝ×ℝ×ℝ) (c : Bool×Fin 3) : ℝ := supportNumerator c.1 c.2 b

/-- A shared facet retaining both tips is crossed exactly toward increasing
support functional along the fixed spatial tilt. The pure slope in the
normal to that facet orders the actual neighbors. -/
def bipyramidCrossing (b : ℝ×ℝ×ℝ) (a z : Bool×Fin 3) : Prop :=
  (∃ e : ShellEdge, a∈hingeCells (.old e) ∧ z∈hingeCells (.old e)) ∧
    supportClock b a<supportClock b z

def bipyramidChronology (b : ℝ×ℝ×ℝ) : ChronologicalSystem (Bool×Fin 3) ℝ where
  edge := bipyramidCrossing b
  clock := supportClock b
  earlier := (· < ·)
  trans := fun ha hb => lt_trans ha hb
  irrefl := lt_irrefl
  localRise := fun h => h.2

theorem actual_shared_plane_crossing_direction (a z : Bool×Fin 3) (r b : ℝ×ℝ×ℝ)
    (s : ℝ) (hs : 0<s) (hzero : supportClock r a=supportClock r z) :
    supportClock (directionPoint r b s) a < supportClock (directionPoint r b s) z ↔
      supportClock b a < supportClock b z := by
  change supportNumerator a.1 a.2 (directionPoint r b s) <
    supportNumerator z.1 z.2 (directionPoint r b s) ↔ _
  rw [linear_support_along,linear_support_along]
  change supportNumerator a.1 a.2 r=supportNumerator z.1 z.2 r at hzero
  rw [hzero,add_lt_add_iff_left]
  exact mul_lt_mul_iff_of_pos_left hs

theorem actual_bipyramid_crossings_no_cycle (b : ℝ×ℝ×ℝ) (cell : Bool×Fin 3) :
    ¬FuturePath (bipyramidCrossing b) cell cell :=
  (bipyramidChronology b).no_cycle cell

def capPlaneError (R p t : ℝ) (c : Bool) (m : Fin 3) (r : ℝ×ℝ×ℝ) : ℝ :=
  R*t+p*supportNumerator c m r-p*R

theorem cap_plane_future_crossing_margin (R p t v0 s : ℝ) (c : Bool) (m : Fin 3)
    (r b : ℝ×ℝ×ℝ) (hs : 0<s)
    (margin : 0<R*v0+p*supportNumerator c m b) :
    capPlaneError R p t c m r <
      capPlaneError R p (t+s*v0) c m (directionPoint r b s) := by
  simp only [capPlaneError,linear_support_along]
  have hp := mul_pos hs margin
  linarith

#print axioms bipyramid_support_plane_table
#print axioms actual_shared_plane_crossing_direction
#print axioms actual_bipyramid_crossings_no_cycle
end
end SAQG.Causal

