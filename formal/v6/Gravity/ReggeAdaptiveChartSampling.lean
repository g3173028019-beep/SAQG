import Gravity.ReggePhysicalLocalizedPacking
import Gravity.ReggeAdaptiveHingeGeometry
import Gravity.ReggeChartBarycenter

/-! At fixed chart radius, replacing the true image of the registered
tested hinge point by its affine vertex image gives a quintic adaptive
error when the actual hinge density is quartic. This is separate from
the radius-squared partition residual. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Function
noncomputable section
set_option maxHeartbeats 1100000

theorem ProperParam.embed_eq_barycentric_vertices (P : ProperParam 2) (y : Ref 2) :
    P.embed y=∑ i : Option (Fin 2),baryWeight y i • P.vertex i := by
  have he : (∑ i : Option (Fin 2),baryWeight y i • simplexRefVertex i)=y := by
    rw [Fintype.sum_option]
    simp only [simplexRefVertex,baryWeight,smul_zero,zero_add]
    exact refAxis_sum y
  symm
  simp only [ProperParam.vertex,ProperParam.embed,smul_add,Finset.sum_add_distrib,←Finset.sum_smul,
    baryWeight_total,one_smul,←map_smul,←map_sum,he]

theorem ProperParam.chart_sample_is_affine_image (P P' : ProperParam 2)
    (Ψ : Coord→Coord) (vertices : ∀ i,P'.vertex i=Ψ (P.vertex i)) (y : Ref 2) :
    P'.embed y=P.affineVertexImage Ψ y := by
  rw [P'.embed_eq_barycentric_vertices]
  unfold ProperParam.affineVertexImage
  simp only [vertices]

variable {Q T E H : Type} [Fintype Q] [Fintype H] [DecidableEq Q]
variable {cell : Q→SpacelikeCell4}

theorem physical_adaptive_chart_sample_replacement
    (D : PhysicalDevelopedRegistry T H) (M : MeshFaceIncidences Q T E cell D.A)
    (disjoint : Pairwise (Disjoint on fun q => interior (cell q).S.physicalSimplex))
    (a C A B F : ℝ) (ha : 0≤a) (hC : 0≤C) (hA : 0≤A) (hB : 0≤B) (hF : 0≤F)
    (size : ∀ q,(cell q).S.h≤a)
    (shape : ∀ q,‖((cell q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (z : H→Ref 2) (hz : ∀ h,z h∈solid 2)
    (P' : H→ProperParam 2) (Ψ : Coord→Coord)
    (hV : ∀ h i,(P' h).vertex i=Ψ ((physicalAnchor D.A (D.ref h)).triangle.vertex i))
    (hΨ : ∀ h i, let P := (physicalAnchor D.A (D.ref h)).triangle
      ‖Ψ (P.vertex i)-Ψ (P.embed (z h))‖≤A*‖P.vertex i-P.embed (z h)‖)
    (φ : Coord→ℝ) (hφ : ∀ x y,|φ x-φ y|≤B*‖x-y‖)
    (amp : H→ℝ) (hAmp : ∀ h,|amp h|≤F*(D.localHingeScale h)^4) :
    |(∑ h : H,φ ((P' h).embed (z h))*amp h)-
      (∑ h : H,φ (Ψ (D.registeredSample z h))*amp h)|≤
      (2*B*A*F)*(a*(physicalAdaptiveCountConstant C*
        (volume : Measure Coord).real (⋃ q,(cell q).S.physicalSimplex))) := by
  let k := 2*B*A*F
  have hk : 0≤k := by unfold k; positivity
  have he (h : H) :
      |φ ((P' h).embed (z h))*amp h-φ (Ψ (D.registeredSample z h))*amp h|≤
        k*(D.localHingeScale h)^5 := by
    let P := (physicalAnchor D.A (D.ref h)).triangle
    have hP : ‖P.tangent‖≤2*D.localHingeScale h := D.triangle_tangent_le_localHingeScale h
    have hI := P.sampled_test_chart_interpolation_error Ψ φ (z h) (hz h) A B hA hB (hΨ h) hφ
    have hQ : (P' h).embed (z h)=P.affineVertexImage Ψ (z h) :=
      P.chart_sample_is_affine_image (P' h) Ψ (hV h) (z h)
    have hEst : |φ ((P' h).embed (z h))-φ (Ψ (D.registeredSample z h))|≤
        (2*B*A)*D.localHingeScale h := by
      rw [hQ]
      exact hI.trans ((mul_le_mul_of_nonneg_left hP (by positivity)).trans_eq (by ring))
    rw [←sub_mul,abs_mul]
    calc
      _≤((2*B*A)*D.localHingeScale h)*(F*(D.localHingeScale h)^4) :=
        mul_le_mul hEst (hAmp h) (abs_nonneg _) (by
          have : 0≤D.localHingeScale h := (D.localHingeScale_pos h).le
          positivity)
      _=_ := by unfold k; ring
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑ h : H,k*(D.localHingeScale h)^5 := Finset.sum_le_sum (fun h _ => he h)
    _=k*(∑ h : H,(D.localHingeScale h)^5) := by rw [Finset.mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left
      (physical_registered_adaptive_four_five D M disjoint a C ha hC size shape).2 hk

#print axioms ProperParam.chart_sample_is_affine_image
#print axioms physical_adaptive_chart_sample_replacement
end
end SAQG.Sections.Gravity.ReggeInterpolation
