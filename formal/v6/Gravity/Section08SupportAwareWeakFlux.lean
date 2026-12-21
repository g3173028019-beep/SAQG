import Gravity.ReggePhysicalWeakLimit

/-! Green/Stokes on a true local mesh does not require fictitious
closure of halo hinge cycles. An excluded incidence uses its whole
proper triangle to test disjointness; artificial exterior faces
likewise use their whole tetrahedra for the first derivative flux. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes SAQG.Gravity
open scoped BigOperators ContDiff Function
noncomputable section
set_option maxHeartbeats 2100000

theorem ProperParam.actual_test_zero_off_whole_image {n : ℕ} (P : ProperParam n)
    (φ : Coord→ℝ) (hφ : Continuous φ) (disjoint : Disjoint (tsupport φ) (P.embed '' solid n)) :
    (∫ x,φ x ∂P.measure)=0 := by
  rw [P.integral_measure _ hφ.measurable,ProperParam.testedArea]
  have Z : (∫ y in solid n,φ (P.embed y))=∫ _ in solid n,(0:ℝ) := by
    apply setIntegral_congr_fun (solid_closed n).measurableSet
    intro y hy
    exact image_eq_zero_of_notMem_tsupport (fun h=>Set.disjoint_left.mp disjoint h ⟨y,hy,rfl⟩)
  rw [Z,integral_zero,mul_zero]

def activeLocalCrossing {T H : Type} [Fintype T] [DecidableEq H]
    (A : T→AdjacentSpacelikeFacet) (label : T→TriangleLabel→Option H)
    (side : T→TriangleLabel→Side) (p : Coord→EdgeMetric Coord) (h : H) : ℝ :=
  -(∑ t : T,∑ i : TriangleLabel,if label t i=some h then crossingGluing (1/2) (side t i)
    ((A t).incidenceJet p (side t i) i (A t).future)
    ((A t).incidenceJet p (side t i) i (A t).past) else 0)

theorem original_support_partial_facet_green {T H : Type}
    [Fintype T] [Fintype H] [DecidableEq H]
    (A : T→AdjacentSpacelikeFacet) (label : T→TriangleLabel→Option H)
    (side : T→TriangleLabel→Side) (registered : H→ProperParam 2)
    (p : Coord→EdgeMetric Coord) (φ : Coord→ℝ) (hφ : ContDiff ℝ 1 φ)
    (closed : ∀ t i h,label t i=some h→∃ σ : Equiv.Perm (Option (Fin 2)),∀ j,
      ((A t).facet.triangleProperParam i).vertex j=(registered h).vertex (σ j))
    (halo : ∀ t i,label t i=none→Disjoint (tsupport φ)
      (((A t).facet.triangleProperParam i).embed '' solid 2)) :
    (∑ t : T,∫ x,derivativeIn ((A t).facet.tangent ((A t).raised p)) φ x ∂(A t).facet.properMeasure)=
      ∑ h : H,2*activeLocalCrossing A label side p h*(∫ x,φ x ∂(registered h).measure) := by
  classical
  let angle := fun t i=>crossingGluing (1/2) (side t i)
    ((A t).incidenceJet p (side t i) i (A t).future)
    ((A t).incidenceJet p (side t i) i (A t).past)
  let area := fun h=>∫ x,φ x ∂(registered h).measure
  have ij (t : T) (i : TriangleLabel) : (A t).testedTriangleFlux p φ i=
      ∑ h : H,if label t i=some h then 2*(-angle t i)*area h else 0 := by
    rw [(A t).testedTriangleFlux_crossing p φ (side t i) i,(A t).facet.triangleMeasure_from_chart]
    change 2*(-angle t i)*(∫ x,φ x ∂((A t).facet.triangleProperParam i).measure)=_
    cases e : label t i with
    | none =>
      rw [((A t).facet.triangleProperParam i).actual_test_zero_off_whole_image φ hφ.continuous (halo t i e)]
      simp
    | some h =>
      obtain ⟨σ,C⟩ := closed t i h e
      rw [(registered h).same_vertices_measure ((A t).facet.triangleProperParam i) σ C]
      simp [Finset.sum_ite_eq,area]
  simp_rw [(A _).jump_flux_sum p φ hφ,ij]
  have hswap :
      (∑ t : T,∑ i : TriangleLabel,∑ h : H,if label t i=some h then 2*(-angle t i)*area h else 0)=
        ∑ h : H,∑ t : T,∑ i : TriangleLabel,if label t i=some h then 2*(-angle t i)*area h else 0 := by
    trans ∑ t : T,∑ h : H,∑ i : TriangleLabel,if label t i=some h then 2*(-angle t i)*area h else 0
    · exact Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    · exact Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl
  intro h _
  change (∑ t : T,∑ i : TriangleLabel,if label t i=some h then 2*(-angle t i)*area h else 0)=
    2*(-(∑ t : T,∑ i : TriangleLabel,if label t i=some h then angle t i else 0))*area h
  simp_rw [←Finset.sum_neg_distrib,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem original_support_local_mesh_weak_flux {Q T E H : Type}
    [Fintype Q] [Fintype T] [Fintype E] [Fintype H] [DecidableEq H]
    (A : T→AdjacentSpacelikeFacet) (cell : Q→SpacelikeCell4) (M : MeshFaceIncidences Q T E cell A)
    (hd : Pairwise (Disjoint on fun q=>interior (cell q).S.physicalSimplex))
    (p : Coord→EdgeMetric Coord) (k : ComponentField)
    (hReg : ∀ q i j,(fun x=>k x i j)=ᵐ[volume.restrict (cell q).S.physicalSimplex]
      (fun _=>interpolant (cell q).S p (axis i) (axis j)))
    (label : T→TriangleLabel→Option H) (side : T→TriangleLabel→Side) (registered : H→ProperParam 2)
    (φ : Coord→ℝ) (hφ : ContDiff ℝ 2 φ)
    (matched : ∀ t i h,label t i=some h→∃ σ : Equiv.Perm (Option (Fin 2)),∀ j,
      ((A t).facet.triangleProperParam i).vertex j=(registered h).vertex (σ j))
    (halo : ∀ t i,label t i=none→Disjoint (tsupport φ)
      (((A t).facet.triangleProperParam i).embed '' solid 2))
    (exterior : ∀ e : E,Disjoint (tsupport φ)
      (((cell (M.occurrence (.inr e)).1).S.boundaryProperParam (M.occurrence (.inr e)).2).embed '' solid 3)) :
    invariantVolumeFactor*weakFlatScalarOn (⋃ q,(cell q).S.physicalSimplex) inverseBackground k φ=
      ∑ h : H,2*activeLocalCrossing A label side p h*(∫ x,φ x ∂(registered h).measure) := by
  rw [mesh_weak_proper_faces cell hd k p hReg φ hφ,←original_support_partial_facet_green A label side registered p φ
    (hφ.of_le (by norm_num)) matched halo]
  let B := fun q : Q×Vtx=>(cell q.1).S.properScalarFace p φ q.2
  have hB : (∑ q : Q,∑ j : Vtx,B (q,j))=∑ f : Q×Vtx,B f := (Fintype.sum_prod_type B).symm
  change (∑ q : Q,∑ j : Vtx,B (q,j))=_
  rw [hB,←Equiv.sum_comp M.occurrence B,Fintype.sum_sum_type]
  have h0 (e : E) : B (M.occurrence (.inr e))=0 := by
    have ex (a : Fin 4) := ((cell (M.occurrence (.inr e)).1).S.boundaryProperParam
      (M.occurrence (.inr e)).2).testDerivative_zero_of_disjoint φ hφ (axis a) (exterior e)
    simp only [B,AffineCell.properScalarFace,ex,mul_zero,Finset.sum_const_zero]
  simp only [h0,Finset.sum_const_zero,add_zero]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro t _
  exact (M.interior t).scalar_face_pair p φ hφ

#print axioms ProperParam.actual_test_zero_off_whole_image
#print axioms original_support_partial_facet_green
#print axioms original_support_local_mesh_weak_flux
end
end SAQG.Sections.Gravity.ReggeInterpolation
