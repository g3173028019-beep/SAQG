import Causal.OpenBoundary
import Gravity.FlatAlgebra
import Mathlib.Tactic

/-! A finite area-closure input for the local conormal chain is computable
from the actual spacelike tetrahedron's coordinates in its rest frame.
The common sign is future/past, never four independently chosen signs. -/
namespace SAQG.Causal
open scoped BigOperators
open SAQG.Sections.Gravity
noncomputable section

def actualTetAreaConormal (u v w : V3 ℝ) (face : Fin 4) (i : Fin 3) : ℝ :=
  let ff := orientedTetFaces u v w
  let q := if face=0 then ff.a else if face=1 then ff.b else if face=2 then ff.c else ff.d
  if i=0 then q.x else if i=1 then q.y else q.z

theorem actual_tet_area_conormal_closure (u v w : V3 ℝ) (i : Fin 3) :
    (∑ face : Fin 4, actualTetAreaConormal u v w face i)=0 := by
  have h := tet_area_closure u v w
  rw [Fin.sum_univ_four]
  fin_cases i
  · simpa [actualTetAreaConormal] using h.1
  · simpa [actualTetAreaConormal] using h.2.1
  · simpa [actualTetAreaConormal] using h.2.2

/-- Signed unit conormal using the geometrically matched positive face area
(area = one half the norm of the respective cross product). -/
def signedTetUnitConormal (u v w : V3 ℝ) (area : Fin 4→ℝ) (s : ℝ)
    (face : Fin 4) (i : Fin 3) : ℝ :=
  s*actualTetAreaConormal u v w face i/(2*area face)

theorem actual_signed_tet_weighted_conormal_closure (u v w : V3 ℝ)
    (area : Fin 4→ℝ) (ha : ∀ f, area f≠0) (s : ℝ) (i : Fin 3) :
    (∑ h : Fin 4, area h*signedTetUnitConormal u v w area s h i)=0 := by
  have hp (f : Fin 4) : area f*signedTetUnitConormal u v w area s f i =
      s/2 * actualTetAreaConormal u v w f i := by
    unfold signedTetUnitConormal
    field_simp [ha]
  simp only [hp, ← Finset.mul_sum, actual_tet_area_conormal_closure, mul_zero]

/-- This is the contraction required by the finite anchored Hessian;
the area's weighted closure is inherited from the actual vertices. -/
theorem actual_tet_weighted_angular_work_zero (u v w : V3 ℝ)
    (area : Fin 4→ℝ) (ha : ∀ f, area f≠0) (s : ℝ) (speed : Fin 3→ℝ) :
    (∑ h : Fin 4, area h * ∑ i : Fin 3, signedTetUnitConormal u v w area s h i * speed i)=0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp only [← mul_assoc, ← Finset.sum_mul, actual_signed_tet_weighted_conormal_closure u v w area ha,zero_mul]

#print axioms actual_tet_weighted_angular_work_zero
end
end SAQG.Causal

