import Gravity.ReggeNormalizedConormalCoefficient
import Gravity.ReggeUniformPhysicalWedge

/-! The actual unit conormal's Euclidean norm is controlled by
facet coercivity and the facet tangent operator norm. This supplies
the real normalized Gram recovery coefficient bound rather than
assuming an operator norm bound on recovered angles. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000

theorem SpacelikeAffineFacet.physical_conormal_norm_sq_of_coercive
    (F : SpacelikeAffineFacet) (k : Fin 3) (h m C : ℝ) (hm : 0<m)
    (ht : ‖F.tangent‖≤C*h)
    (hc : ∀ u : Ref 3,m*h^2*‖u‖^2≤lorentz (F.tangent u) (F.tangent u)) :
    ‖F.outwardLower k‖^2≤C^2/m := by
  let u := F.outwardLowerCoordinate k
  have hEq : F.tangent u=F.outwardLower k := F.outwardLowerCoordinate_apply k
  have hU := hc u
  rw [hEq,F.outwardLower_unit] at hU
  have hN : ‖F.outwardLower k‖≤C*h*‖u‖ := by
    rw [←hEq]
    exact (F.tangent.le_opNorm u).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  apply (le_div_iff₀ hm).2
  calc
    _ = m*‖F.outwardLower k‖^2 := mul_comm _ _
    _≤m*(C*h*‖u‖)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hN _) hm.le
    _=C^2*(m*h^2*‖u‖^2) := by ring
    _≤C^2 := (mul_le_mul_of_nonneg_left hU (sq_nonneg C)).trans_eq (mul_one _)

theorem PlaneIncidence.physical_ray_norm_sq_of_lower_facet_margin {P : PhysicalNormalPlane}
    (X : PlaneIncidence P) (h m C : ℝ) (hm : 0<m)
    (ht : ‖(X.A.lowerChart X.i).tangent‖≤C*h)
    (hc : ∀ u : Ref 3,m*h^2*‖u‖^2≤lorentz ((X.A.lowerChart X.i).tangent u)
       ((X.A.lowerChart X.i).tangent u)) :
    ‖P.physical X.ray‖^2≤C^2/m := by
  have hn : ‖P.physical X.ray‖=‖(X.A.lowerChart X.i).outwardLower (lowerLabel X.i)‖ := by
    rw [X.axis_coordinates]
    unfold PlaneIncidence.axis
    cases X.side <;>
      simp only [adaptedTriangleAxis,norm_neg,PlaneIncidence.conormal,X.A.conormal_is_lower]
  rw [hn]
  exact (X.A.lowerChart X.i).physical_conormal_norm_sq_of_coercive (lowerLabel X.i) h m C hm ht hc

theorem normalizedWedgeFrame_coeff_of_physical_bounds (P : PhysicalNormalPlane)
    (S : AffineCell) (a R C W : ℝ) (u v : NVec ℝ)
    (ha : 0<a) (hS : 0<S.h) (hR : 0≤R) (hC : 0≤C)
    (ratio : a/S.h≤R) (shape : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (hinge : ‖P.triangle.tangent‖≤2*a) (hu : ‖P.physical u‖≤W) (hv : ‖P.physical v‖≤W) :
    ∀ i k, ‖a*S.directionCoeffs (normalizedWedgeFrame P a u v i) k‖≤R*C*max 2 W := by
  have hAxis (k : Fin 2) : ‖refAxis k‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
    intro j
    by_cases h : k=j <;> simp [refAxis,h]
  have ht (k : Fin 2) : ‖a⁻¹ • P.triangle.tangent (refAxis k)‖≤2 := by
    have hT := ((P.triangle.tangent).le_opNorm (refAxis k)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hAxis k)).trans hinge)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact (mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr ha.le)).trans_eq
      (by field_simp [ha.ne'])
  have hw (i : Fin 4) : ‖normalizedWedgeFrame P a u v i‖≤max 2 W := by
    fin_cases i
    · exact (ht 0).trans (le_max_left _ _)
    · exact (ht 1).trans (le_max_left _ _)
    · exact hu.trans (le_max_right _ _)
    · exact hv.trans (le_max_right _ _)
  intro i k
  exact normalizedDirectionCoeff_bound S a R C (max 2 W) ha.le hS hR hC ratio shape
    (normalizedWedgeFrame P a u v i) (hw i) k

#print axioms SpacelikeAffineFacet.physical_conormal_norm_sq_of_coercive
#print axioms PlaneIncidence.physical_ray_norm_sq_of_lower_facet_margin
#print axioms normalizedWedgeFrame_coeff_of_physical_bounds
end
end SAQG.Sections.Gravity.ReggeInterpolation
