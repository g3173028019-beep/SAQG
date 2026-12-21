import Gravity.CollisionNormalGeometry
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! Actual scalar curvature of the axial double-null plane and reduction with
a possibly curved two-dimensional screen. The axial and transverse traces
are computed separately; the intrinsic screen curvature is retained. -/
namespace SAQG.Sections.Gravity.Collision
open Matrix
noncomputable section

structure OrbitSecondPoint extends OrbitPoint where
  σuu : ℝ
  σuv : ℝ
  σvv : ℝ

def OrbitSecondPoint.ddσ (P : OrbitSecondPoint) (a b : Fin 2) : ℝ :=
  if a=b then (if a=0 then P.σuu else P.σvv) else P.σuv

def OrbitSecondPoint.dgamma (P : OrbitSecondPoint) (a k i j : Fin 2) : ℝ :=
  if k=i ∧ i=j then 2*P.ddσ a i else 0

def OrbitSecondPoint.ricci (P : OrbitSecondPoint) (i j : Fin 2) : ℝ :=
  ∑ k : Fin 2, (P.dgamma k k i j-P.dgamma j k i k+
    ∑ l : Fin 2, (P.toOrbitPoint.gamma k k l*P.toOrbitPoint.gamma l i j-
      P.toOrbitPoint.gamma k j l*P.toOrbitPoint.gamma l i k))

theorem actual_double_null_ricci (P : OrbitSecondPoint) (i j : Fin 2) :
    P.ricci i j=if i=j then 0 else -2*P.σuv := by
  simp only [OrbitSecondPoint.ricci,actual_normal_christoffel]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two,OrbitSecondPoint.dgamma,OrbitSecondPoint.ddσ,OrbitPoint.ds,←neg_mul]

theorem actual_double_null_scalar (P : OrbitSecondPoint) :
    (∑ i : Fin 2,∑ j : Fin 2,P.toOrbitPoint.inverse i j*P.ricci i j)=
    4*P.σuv/P.toOrbitPoint.m := by
  simp [Fin.sum_univ_two,OrbitPoint.inverse,actual_double_null_ricci]
  ring

/-- For each screen direction Γ^u_ii=r_v/(2m) and Γ^v_ii=r_u/(2m);
this is their actual derivative along the corresponding base direction. -/
theorem actual_screen_axial_christoffel_derivative
    (m rv : ℝ→ℝ) (t md ruv : ℝ) (M : 0<m t)
    (A : HasDerivAt m md t) (B : HasDerivAt rv ruv t) :
    HasDerivAt (fun s=>rv s/(2*m s))
      (ruv/(2*m t)-rv t*md/(2*(m t)^2)) t := by
  have H := B.div (A.const_mul 2) (by have Z := M; positivity)
  convert H using 1
  field_simp [M.ne']

/-- Screen-normal chart at one event. k is the retained screen Ricci
component, while σ_u and σ_v give the two axial diagonal connections.
The mixed products cancel independently of k and the expansion rates. -/
def actualScreenRicci (k m σu σv r ru rv ruv : ℝ) : ℝ :=
  k+
    (ruv/(2*m)-rv*(2*m*σu)/(2*m^2)+ruv/(2*m)-ru*(2*m*σv)/(2*m^2))+
    (rv/(2*m)*(2*σu+ru/r)+ru/(2*m)*(2*σv+rv/r))-
    2*(rv/(2*m)*(ru/(2*r))+ru/(2*m)*(rv/(2*r)))

theorem actual_screen_ricci_retains_intrinsic_curvature
    (k m σu σv r ru rv ruv : ℝ) (M : 0<m) (R : 0<r) :
    actualScreenRicci k m σu σv r ru rv ruv=k+ruv/m := by
  unfold actualScreenRicci
  field_simp [M.ne',R.ne']
  ring

/-- Mixed axial Ricci obtains precisely the screen trace correction;
the factor two is the number of physical screen directions. -/
def actualMixedAxialRicci (σuv r ru rv ruv : ℝ) : ℝ :=
  -2*σuv-(ruv*r-ru*rv)/r^2-2*(ru/(2*r))*(rv/(2*r))

theorem actual_warped_screen_scalar
    (m σu σv σuv r ru rv ruv k₁ k₂ : ℝ) (M : 0<m) (R : 0<r) :
    -2/m*actualMixedAxialRicci σuv r ru rv ruv+
        (actualScreenRicci k₁ m σu σv r ru rv ruv+
          actualScreenRicci k₂ m σu σv r ru rv ruv)/r =
      4*σuv/m+(k₁+k₂)/r-2*(-2*ruv/m)/r+(-2*ru*rv/m)/(2*r^2) := by
  rw [actual_screen_ricci_retains_intrinsic_curvature _ _ _ _ _ _ _ _ M R,
      actual_screen_ricci_retains_intrinsic_curvature _ _ _ _ _ _ _ _ M R]
  unfold actualMixedAxialRicci
  field_simp [M.ne',R.ne']
  ring

/-- The single local curvature component of the two-dimensional orbit
plane, before choosing a null gauge or imposing any matter equation. -/
def signedAxialPair (i j : Fin 2) : ℝ :=
  if i=j then 0 else if i=0 then 1 else -1

theorem actual_two_dimensional_single_curvature_component
    (C : Fin 2→Fin 2→Fin 2→Fin 2→ℝ)
    (A : ∀ i j k l,C i j k l= -C j i k l)
    (B : ∀ i j k l,C i j k l= -C i j l k)
    (i j k l : Fin 2) :
    C i j k l=signedAxialPair i j*signedAxialPair k l*C 0 1 0 1 := by
  have Z (i k l : Fin 2) : C i i k l=0 := by linarith [A i i k l]
  have Y (i j k : Fin 2) : C i j k k=0 := by linarith [B i j k k]
  have J1 := A 1 0 0 1
  have J2 := B 0 1 1 0
  have J3 : C 1 0 1 0=C 0 1 0 1 := by linarith [A 1 0 1 0,J2]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [signedAxialPair,Z,Y,J1,J2,J3]

/-- The actual physical screen has two directions, so its metric scaling
r γ gives area ratio r, even if the intrinsic curvature is nonconstant. -/
theorem actual_screen_area_ratio (γ : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (R : 0<r) :
    Real.sqrt ((r•γ).det)=r*Real.sqrt γ.det := by
  rw [Matrix.det_smul, Fintype.card_fin,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq R.le]

#print axioms actual_screen_area_ratio
#print axioms actual_two_dimensional_single_curvature_component
#print axioms actual_double_null_ricci
#print axioms actual_double_null_scalar
#print axioms actual_screen_axial_christoffel_derivative
#print axioms actual_screen_ricci_retains_intrinsic_curvature
#print axioms actual_warped_screen_scalar
end
end SAQG.Sections.Gravity.Collision
