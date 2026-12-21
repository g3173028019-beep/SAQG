import Causal.NorthMeasuredPlane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A native facet in the common hinge chart K: the first two registered
spokes fix the marked spatial tangent basis, and the third has a signed
normal-plane section. The determinant is computed with that signed ray;
there is no arbitrary common orientation sign inserted at a crossing. -/
namespace SAQG.Causal.FacetTransport
open Matrix
open scoped Matrix BigOperators
noncomputable section

structure PlaneFacetData where
  a : ℝ
  b : ℝ
  c : ℝ
  x : ℝ
  y : ℝ
  radius : ℝ
  beta : ℝ
  a_pos : 0<a
  c_pos : 0<c
  ray_nonzero : radius≠0

def PlaneFacetData.points (P : PlaneFacetData) (i : Fin 4) : V4 :=
  if i=0 then 0 else if i=1 then fromTuple (0,P.a,0,0) else
  if i=2 then fromTuple (0,P.b,P.c,0) else
    fromTuple (P.radius*Real.sinh P.beta,P.x,P.y,P.radius*Real.cosh P.beta)

def PlaneFacetData.normal (P : PlaneFacetData) : V4 := chartNormal.put (unitT P.beta)

theorem plane_facet_det_formula (a b c x y t z N M : ℝ) :
    (!![N,0,0,t; 0,a,b,x; 0,0,c,y; M,0,0,z] : M4).det = a*c*(N*z-M*t) := by
  let F : M4 := !![N,0,0,t; 0,a,b,x; 0,0,c,y; M,0,0,z]
  change F.det = _
  have h3 : F.submatrix Fin.succ (Fin.succAbove (3:Fin 4)) =
      !![0,a,b; 0,0,c; M,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [det_succ_row_zero,Fin.sum_univ_four]
  simp [F,h3,det_fin_three]
  ring

theorem PlaneFacetData.det_native_mark (P : PlaneFacetData) :
    ((Matrix.of fun k i : Fin 4 =>
      Fin.cases P.normal (fun j : Fin 3 => P.points j.succ-P.points 0) i k) : M4).det =
    P.a*P.c*P.radius := by
  let M : M4 := !![Real.cosh P.beta,0,0,P.radius*Real.sinh P.beta;
      0,P.a,P.b,P.x;0,0,P.c,P.y;Real.sinh P.beta,0,0,P.radius*Real.cosh P.beta]
  have hm : (Matrix.of fun k i : Fin 4 =>
      Fin.cases P.normal (fun j : Fin 3 => P.points j.succ-P.points 0) i k) = M := by
    ext k i
    cases i using Fin.cases with
    | zero =>
      simp only [Matrix.of_apply,Fin.cases_zero,normal,unitT,chartNormal_coordinates]
      fin_cases k <;> rfl
    | succ j =>
      simp only [Matrix.of_apply,Fin.cases_succ]
      fin_cases j <;> fin_cases k <;> norm_num [M,points,fromTuple,Pi.sub_apply]
  rw [hm]
  unfold M
  rw [plane_facet_det_formula]
  have h := Real.cosh_sq_sub_sinh_sq P.beta
  linear_combination P.a*P.c*P.radius*h

def PlaneFacetData.native (P : PlaneFacetData) : NativeFacet where
  points := P.points
  normal := P.normal
  future := by
    unfold normal unitT
    rw [chartNormal_coordinates]
    simpa [fromTuple] using Real.cosh_pos P.beta
  unit := by
    unfold normal
    rw [chartNormal_bilinear]
    have h := Real.cosh_sq_sub_sinh_sq P.beta
    dsimp [unitT]
    nlinarith
  perp := by
    intro i
    unfold normal unitT
    rw [chartNormal_coordinates]
    have h0 : P.points 0=0 := by simp [points]
    rw [h0,sub_zero]
    fin_cases i <;> simp [points,lor,eta4,Matrix.mulVec_diagonal,dotProduct,
      Fin.sum_univ_four,fromTuple]
    ring
  nondegenerate := by
    rw [P.det_native_mark]
    exact mul_ne_zero (mul_ne_zero P.a_pos.ne' P.c_pos.ne') P.ray_nonzero

theorem PlaneFacetData.frame_determinant (P : PlaneFacetData) :
    P.native.frame.det=P.a*P.c*P.radius := P.det_native_mark

theorem PlaneFacetData.actual_projected_ray (P : PlaneFacetData) :
    P.native.hingeRay = P.radius • chartNormal.put (unitS P.beta) := by
  let A := P.native
  have ea : A.edge 0=fromTuple (0,P.a,0,0) := by
    change P.points (0:Fin 3).succ-P.points 0=_
    simp [points]
  have eb : A.edge 1=fromTuple (0,P.b,P.c,0) := by
    change P.points (1:Fin 3).succ-P.points 0=_
    simp [points]
  have ec : A.edge 2=fromTuple (P.radius*Real.sinh P.beta,P.x,P.y,P.radius*Real.cosh P.beta) := by
    change P.points (2:Fin 3).succ-P.points 0=_
    simp [points]
  have det : A.hingeDet=P.a^2*P.c^2 := by
    unfold NativeFacet.hingeDet
    simp only [ea,eb,lor_from_tuple,FixedFacet.lorentzDot4]
    ring
  have r0 : A.rayCoeff0=(P.x-P.b*(P.y/P.c))/P.a := by
    unfold NativeFacet.rayCoeff0
    rw [det]
    simp only [ea,eb,ec,lor_from_tuple,FixedFacet.lorentzDot4]
    field_simp [P.a_pos.ne',P.c_pos.ne']
    ring
  have r1 : A.rayCoeff1=P.y/P.c := by
    unfold NativeFacet.rayCoeff1
    rw [det]
    simp only [ea,eb,ec,lor_from_tuple,FixedFacet.lorentzDot4]
    field_simp [P.a_pos.ne',P.c_pos.ne']
    ring
  change A.hingeRay=P.radius • chartNormal.put _
  rw [NativeFacet.hingeRay,r0,r1,ea,eb,ec]
  unfold unitS
  rw [chartNormal_coordinates]
  funext i
  fin_cases i <;> simp [fromTuple,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  · field_simp [P.a_pos.ne',P.c_pos.ne']
    ring
  · field_simp [P.c_pos.ne']
    ring

theorem PlaneFacetData.projected_ray_sq (P : PlaneFacetData) :
    lor P.native.hingeRay P.native.hingeRay=P.radius^2 := by
  rw [P.actual_projected_ray]
  unfold unitS
  rw [chartNormal_coordinates]
  have h := Real.cosh_sq_sub_sinh_sq P.beta
  simp [lor,eta4,Matrix.mulVec_diagonal,dotProduct,Fin.sum_univ_four,fromTuple,Pi.smul_apply,smul_eq_mul]
  linear_combination P.radius^2*h

#print axioms PlaneFacetData.frame_determinant
#print axioms PlaneFacetData.actual_projected_ray
#print axioms PlaneFacetData.projected_ray_sq
end
end SAQG.Causal.FacetTransport

