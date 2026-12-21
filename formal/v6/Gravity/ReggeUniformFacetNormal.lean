import Gravity.GeometricFacetNormal
import Gravity.ReggeHingeQuadrature

/-! The physical future unit facet normal is uniformly bounded in the
background chart as a consequence of normalized facet coercivity. It
does not require a separately prescribed bound on normal coefficients. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes
noncomputable section
set_option maxHeartbeats 850000

theorem SpacelikeAffineFacet.timeResidual_norm_of_coercive
    (F : SpacelikeAffineFacet) (a C m : ℝ)
    (ha : 0<a) (hm : 0<m) (hC : 0≤C) (ht : ‖F.tangent‖≤C*a)
    (hc : ∀ u : Ref 3,m*a^2*‖u‖^2≤lorentz (F.tangent u) (F.tangent u)) :
    ‖F.timeResidual‖≤‖tilt‖+(C^2*‖flatPairContinuous‖*‖tilt‖)/m := by
  let u := F.timeProjection
  let w := F.tangent u
  let B := ‖flatPairContinuous‖*‖tilt‖
  have hu : ‖w‖≤C*a*‖u‖ :=
    (F.tangent.le_opNorm u).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have hco := hc u
  change m*a^2*‖u‖^2≤flatPair w w at hco
  have hP : flatPair w w=flatPair tilt w := F.time_projection_pair u
  have hB : flatPair tilt w≤B*‖w‖ :=
    (le_abs_self _).trans (flatPair_bound tilt w)
  have hfin : ‖w‖≤(C^2*B)/m := by
    by_cases hU : u=0
    · simp only [w,hU,map_zero,norm_zero]
      positivity
    · have huPos : 0<‖u‖ := norm_pos_iff.mpr hU
      have hnonB : 0≤B := by dsimp [B]; positivity
      have haux : m*a*‖u‖≤B*C := by
        apply (le_of_mul_le_mul_right ?_ (mul_pos ha huPos))
        calc
          _=m*a^2*‖u‖^2 := by ring
          _≤flatPair w w := hco
          _=flatPair tilt w := hP
          _≤B*‖w‖ := hB
          _≤B*(C*a*‖u‖) := mul_le_mul_of_nonneg_left hu hnonB
          _=_ := by ring
      apply (le_div_iff₀ hm).2
      calc
        _≤(C*a*‖u‖)*m := mul_le_mul_of_nonneg_right hu hm.le
        _=C*(m*a*‖u‖) := by ring
        _≤C*(B*C) := mul_le_mul_of_nonneg_left haux hC
        _=_ := by ring
  change ‖tilt-w‖≤_
  apply (norm_sub_le _ _).trans
  refine add_le_add le_rfl (hfin.trans_eq ?_)
  dsimp only [B]
  rw [mul_assoc]

theorem SpacelikeAffineFacet.timeResidual_negative_pair_lower
    (F : SpacelikeAffineFacet) :
    (85/1000:ℝ)≤ -flatPair F.timeResidual F.timeResidual := by
  let u := F.timeProjection
  let w := F.tangent u
  have hP : flatPair w w=flatPair tilt w := F.time_projection_pair u
  have hw : 0≤flatPair w w := by
    by_cases h : u=0
    · simp [w,h]
    · exact (F.spacelike u h).le
  have ht : flatPair tilt tilt= -(85/1000:ℝ) := by
    rw [flatPair_tilt]
    norm_num [d4,tilt]
  change _≤ -flatPair (tilt-w) (tilt-w)
  simp only [map_sub,LinearMap.sub_apply]
  rw [flatPair_comm w tilt,←hP,ht]
  linarith

theorem AdjacentSpacelikeFacet.normal_norm_of_lower_facet_coercive
    (A : AdjacentSpacelikeFacet) (i : TriangleLabel) (a C m : ℝ)
    (ha : 0<a) (hm : 0<m) (hC : 0≤C)
    (ht : ‖(A.lowerChart i).tangent‖≤C*a)
    (hc : ∀ u : Ref 3,m*a^2*‖u‖^2≤lorentz ((A.lowerChart i).tangent u) ((A.lowerChart i).tangent u)) :
    ‖A.normal‖≤(Real.sqrt (85/1000:ℝ))⁻¹*
      (‖tilt‖+(C^2*‖flatPairContinuous‖*‖tilt‖)/m) := by
  let F := A.lowerChart i
  have hn : A.normal=F.computedNormal :=
    F.normal_unique A.normal A.normalUnit A.normalFuture (A.normal_in_lower_chart i)
  rw [hn,SpacelikeAffineFacet.computedNormal,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hsmall : 0<Real.sqrt (85/1000:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hInv : (Real.sqrt (-flatPair F.timeResidual F.timeResidual))⁻¹≤(Real.sqrt (85/1000:ℝ))⁻¹ := by
    rw [inv_eq_one_div,inv_eq_one_div]
    exact one_div_le_one_div_of_le hsmall (Real.sqrt_le_sqrt F.timeResidual_negative_pair_lower)
  have hInv0 : 0≤(Real.sqrt (85/1000:ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_right hInv (norm_nonneg F.timeResidual)).trans
    (mul_le_mul_of_nonneg_left (F.timeResidual_norm_of_coercive a C m ha hm hC ht hc) hInv0)

#print axioms SpacelikeAffineFacet.timeResidual_norm_of_coercive
#print axioms SpacelikeAffineFacet.timeResidual_negative_pair_lower
#print axioms AdjacentSpacelikeFacet.normal_norm_of_lower_facet_coercive
end
end SAQG.Sections.Gravity.ReggeInterpolation
