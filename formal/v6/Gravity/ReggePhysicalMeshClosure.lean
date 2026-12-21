import Gravity.PhysicalDevelopedCircuit
import Gravity.ProperCellFaceOrientation
import Gravity.ReggeRestContraction
import Gravity.AffineMeshBoundary

/-! Join the physical oriented 4-D cell boundary to already constructed
normal holonomies. Finite mesh topology is an incidence bijection
between actual cell/facet occurrences and interior pairs or exposed
facets; geometric assumptions compare actual vertices and apex sides. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators ContDiff Function
noncomputable section
set_option maxHeartbeats 900000

theorem move_mesh_sum {Q : Type} [Fintype Q] (f : Q → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a, ∑ b, ∑ i, ∑ j, ∑ q, f q a b i j) = ∑ q, ∑ a, ∑ b, ∑ i, ∑ j, f q a b i j := by
  calc
    _ = ∑ a,∑ b,∑ i,∑ q,∑ j,f q a b i j := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
    _ = ∑ a,∑ b,∑ q,∑ i,∑ j,f q a b i j := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
    _ = ∑ a,∑ q,∑ b,∑ i,∑ j,f q a b i j := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

def AffineCell.properScalarFace (S : AffineCell) (p : Coord → EdgeMetric Coord)
    (φ : Coord → ℝ) (f : Vtx) : ℝ :=
  ∑ a : Fin 4,∑ b : Fin 4,∑ i : Fin 4,∑ j : Fin 4,
    weight inverseBackground a b i j*interpBilinear S p (axis i) (axis j)*
      (-flatPair (axis b) (S.boundaryOutward f))*
      (∫ x, derivativeIn (axis a) φ x ∂(S.boundaryProperParam f).measure)

structure SpacelikeCell4 where
  S : AffineCell
  size_pos : 0<S.h
  lower_pos : ∀ k, 0<(S.lowerFaceGram k).det
  cap_pos : 0<((S.rebaseCell (lowerCapSwap 3 0)).lowerFaceGram 0).det

theorem mesh_weak_proper_faces {Q : Type} [Fintype Q] (cell : Q → SpacelikeCell4)
    (hd : Pairwise (Disjoint on fun q => interior (cell q).S.physicalSimplex))
    (k : ComponentField) (p : Coord → EdgeMetric Coord)
    (hReg : ∀ q i j, (fun x => k x i j)=ᵐ[volume.restrict (cell q).S.physicalSimplex]
      (fun _ => interpolant (cell q).S p (axis i) (axis j)))
    (φ : Coord → ℝ) (hφ : ContDiff ℝ 2 φ) :
    invariantVolumeFactor*weakFlatScalarOn (⋃ q,(cell q).S.physicalSimplex) inverseBackground k φ =
      ∑ q : Q, ∑ f : Vtx, (cell q).S.properScalarFace p φ f := by
  rw [mesh_weak_distribution_faces (fun q => (cell q).S) hd
    (fun q => (cell q).size_pos) k p inverseBackground hReg φ hφ]
  simp_rw [Finset.mul_sum]
  rw [move_mesh_sum]
  apply Finset.sum_congr rfl
  intro q _
  let S := (cell q).S
  have hl (a b i j : Fin 4) :
      invariantVolumeFactor*(weight inverseBackground a b i j*interpolant S p (axis i) (axis j)*
        S.faceTestFlux (axis b) (derivativeIn (axis a) φ)) =
        ∑ f : Vtx, weight inverseBackground a b i j*interpBilinear S p (axis i) (axis j)*
          (-flatPair (axis b) (S.boundaryOutward f))*
          (∫ x, derivativeIn (axis a) φ x ∂(S.boundaryProperParam f).measure) := by
    have htemp : Continuous (derivativeIn (axis a) φ) :=
      (directional_contDiff_one hφ _).continuous
    rw [show invariantVolumeFactor*(weight inverseBackground a b i j*interpolant S p (axis i) (axis j)*
        S.faceTestFlux (axis b) (derivativeIn (axis a) φ))=
      (weight inverseBackground a b i j*interpolant S p (axis i) (axis j))*
        (invariantVolumeFactor*S.faceTestFlux (axis b) (derivativeIn (axis a) φ)) by ring]
    rw [S.faceTestFlux_proper (cell q).size_pos (cell q).lower_pos (cell q).cap_pos
      (axis b) _ htemp,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    change _=weight inverseBackground a b i j*interpolant S p (axis i) (axis j)*
      (-flatPair (axis b) (S.boundaryOutward f))*
      (∫ x, derivativeIn (axis a) φ x ∂(S.boundaryProperParam f).measure)
    ring
  calc
    _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ f : Vtx,
          weight inverseBackground a b i j*interpBilinear S p (axis i) (axis j)*
          (-flatPair (axis b) (S.boundaryOutward f))*
          (∫ x, derivativeIn (axis a) φ x ∂(S.boundaryProperParam f).measure) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      exact hl a b i j
    _ = _ := move_mesh_sum _

structure TrueInteriorFace (U V : SpacelikeCell4) (u v : Vtx) (A : AdjacentSpacelikeFacet) where
  future_cell : U.S=A.future
  past_cell : V.S=A.past
  future_perm : Equiv.Perm FacetLabel
  past_perm : Equiv.Perm FacetLabel
  future_vertices : ∀ j,(U.S.boundaryProperParam u).vertex j=
    A.facet.toProperParam.vertex (future_perm j)
  past_vertices : ∀ j,(V.S.boundaryProperParam v).vertex j=
    A.facet.toProperParam.vertex (past_perm j)
  future_apex : flatPair A.normal (U.S.boundaryApexVector u)<0
  past_apex : 0<flatPair A.normal (V.S.boundaryApexVector v)

theorem TrueInteriorFace.properMeasure_eq (F : SpacelikeAffineFacet) :
    F.toProperParam.measure=F.properMeasure := by
  unfold ProperParam.measure SpacelikeAffineFacet.properMeasure
  rw [F.toProperParam_density]
  rfl

theorem TrueInteriorFace.scalar_face_pair {U V : SpacelikeCell4} {u v : Vtx}
    {A : AdjacentSpacelikeFacet} (I : TrueInteriorFace U V u v A)
    (p : Coord → EdgeMetric Coord) (φ : Coord → ℝ) (hφ : ContDiff ℝ 2 φ) :
    U.S.properScalarFace p φ u+V.S.properScalarFace p φ v=
      ∫ x, derivativeIn (A.facet.tangent (A.raised p)) φ x ∂A.facet.properMeasure := by
  have hm₁ := A.facet.toProperParam.same_vertices_measure _ I.future_perm I.future_vertices
  have hm₂ := A.facet.toProperParam.same_vertices_measure _ I.past_perm I.past_vertices
  have hn₁ := (U.S.outwardNormal_from_apex u U.size_pos U.lower_pos U.cap_pos
    A.facet A.normal A.normalUnit A.normalFacet I.future_perm I.future_vertices).2 I.future_apex
  have hn₂ := (V.S.outwardNormal_from_apex v V.size_pos V.lower_pos V.cap_pos
    A.facet A.normal A.normalUnit A.normalFacet I.past_perm I.past_vertices).1 I.past_apex
  unfold AffineCell.properScalarFace
  simp_rw [hm₁,hm₂,TrueInteriorFace.properMeasure_eq,hn₁,hn₂,I.future_cell,I.past_cell]
  simp only [map_neg,neg_neg,←Finset.sum_add_distrib]
  have hterm (a b i j : Fin 4) :
      weight inverseBackground a b i j * interpBilinear A.future p (axis i) (axis j) *
        flatPair (axis b) A.normal *
        (∫ x, derivativeIn (axis a) φ x ∂A.facet.properMeasure) +
      weight inverseBackground a b i j * interpBilinear A.past p (axis i) (axis j) *
        (-flatPair (axis b) A.normal) *
        (∫ x, derivativeIn (axis a) φ x ∂A.facet.properMeasure) =
      (weight inverseBackground a b i j * A.jumpBilin p (axis i) (axis j) *
        flatPair A.normal (axis b)) *
        (∫ x, derivativeIn (axis a) φ x ∂A.facet.properMeasure) := by
    rw [flatPair_comm A.normal (axis b)]
    simp only [AdjacentSpacelikeFacet.jumpBilin,LinearMap.sub_apply]
    ring
  simp_rw [hterm]
  have hf (a : Fin 4) :
      (∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        (weight inverseBackground a b i j*A.jumpBilin p (axis i) (axis j)*
          flatPair A.normal (axis b))*(∫ x, derivativeIn (axis a) φ x ∂A.facet.properMeasure)) =
      (A.facet.tangent (A.raised p)) a*(∫ x, derivativeIn (axis a) φ x ∂A.facet.properMeasure) := by
    rw [←A.rest_contracted_component p a]
    simp only [Finset.sum_mul]
  simp_rw [hf]
  let W := A.facet.tangent (A.raised p)
  have hde (x : Coord) : derivativeIn (A.facet.tangent (A.raised p)) φ x=
      ∑ a : Fin 4,W a*derivativeIn (axis a) φ x :=
    (map_axis_expansion ((fderiv ℝ φ x).toLinearMap) W).symm
  have hM : A.facet.properMeasure=A.facet.toProperParam.measure :=
    (TrueInteriorFace.properMeasure_eq A.facet).symm
  have hI (x : Coord) := ProperParam.integral_measure A.facet.toProperParam
    (derivativeIn x φ) (directional_contDiff_one hφ x).continuous.measurable
  simp_rw [hM,hI]
  unfold ProperParam.testedArea
  simp_rw [hde]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  · intro a _
    apply ContinuousOn.integrableOn_compact (solid_compact 3)
    apply Continuous.continuousOn
    exact continuous_const.mul ((directional_contDiff_one hφ (axis a)).continuous.comp
      A.facet.toProperParam.embed_continuous)

structure MeshFaceIncidences (Q T E : Type) (cell : Q → SpacelikeCell4)
    (A : T → AdjacentSpacelikeFacet) where
  occurrence : ((T×Bool)⊕E) ≃ (Q×Vtx)
  interior : ∀ t, TrueInteriorFace
    (cell (occurrence (.inl (t,true))).1)
    (cell (occurrence (.inl (t,false))).1)
    (occurrence (.inl (t,true))).2
    (occurrence (.inl (t,false))).2 (A t)

theorem mesh_exact_linearized_hinge_formula {Q T E H : Type}
    [Fintype Q] [Fintype T] [Fintype E] [Fintype H] [DecidableEq H]
    (D : PhysicalDevelopedRegistry T H) (cell : Q → SpacelikeCell4)
    (M : MeshFaceIncidences Q T E cell D.A)
    (hd : Pairwise (Disjoint on fun q => interior (cell q).S.physicalSimplex))
    (k : ComponentField) (p : Coord → EdgeMetric Coord)
    (hReg : ∀ q i j, (fun x => k x i j)=ᵐ[volume.restrict (cell q).S.physicalSimplex]
      (fun _ => interpolant (cell q).S p (axis i) (axis j)))
    (φ : Coord → ℝ) (hφ : ContDiff ℝ 2 φ)
    (exterior_zero : ∀ e : E, ∀ a : Fin 4,
        (∫ x, derivativeIn (axis a) φ x ∂
          ((cell (M.occurrence (.inr e)).1).S.boundaryProperParam (M.occurrence (.inr e)).2).measure)=0) :
    invariantVolumeFactor*weakFlatScalarOn (⋃ q,(cell q).S.physicalSimplex)
        inverseBackground k φ =
      ∑ h : H, 2*D.defect p h*(∫ x, φ x ∂(physicalAnchor D.A (D.ref h)).triangle.measure) := by
  rw [mesh_weak_proper_faces cell hd k p hReg φ hφ,
    ←exact_physical_facets_developed_defect D p φ (hφ.of_le (by norm_num))]
  let B := fun q : Q×Vtx => (cell q.1).S.properScalarFace p φ q.2
  have hB : (∑ q : Q,∑ j : Vtx,B (q,j))=∑ f : Q×Vtx,B f :=
    (Fintype.sum_prod_type B).symm
  change (∑ q : Q,∑ j : Vtx,B (q,j))=_
  rw [hB,←Equiv.sum_comp M.occurrence B,Fintype.sum_sum_type]
  have h0 (e : E) : B (M.occurrence (.inr e))=0 := by
    simp only [B,AffineCell.properScalarFace,exterior_zero,mul_zero,Finset.sum_const_zero]
  simp only [h0,Finset.sum_const_zero,add_zero]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro t _
  exact (M.interior t).scalar_face_pair p φ hφ

theorem ProperParam.testDerivative_zero_of_disjoint {n : ℕ} (P : ProperParam n)
    (φ : Coord → ℝ) (hφ : ContDiff ℝ 2 φ) (v : Coord)
    (hd : Disjoint (tsupport φ) (P.embed '' solid n)) :
    (∫ x, derivativeIn v φ x ∂P.measure)=0 := by
  rw [P.integral_measure _ (directional_contDiff_one hφ v).continuous.measurable,
    ProperParam.testedArea]
  have h0 : (∫ y in solid n, derivativeIn v φ (P.embed y))=
      ∫ _ in solid n, (0:ℝ) := by
    apply setIntegral_congr_fun (solid_closed n).measurableSet
    intro y hy
    have hn : P.embed y∉tsupport φ := fun h => Set.disjoint_left.mp hd h ⟨y,hy,rfl⟩
    change (fderiv ℝ φ (P.embed y)) v=0
    rw [fderiv_of_notMem_tsupport ℝ hn] <;> rfl
  rw [h0,integral_zero,mul_zero]

/-- The source uses interior compact smooth scalar tests; C² is enough
for the exact finite linearized identity. The support is registered
apart from the true exposed physical tetrahedra. The volume multiplier
converts coordinate Lebesgue volume to invariant flat Lorentz volume. -/
theorem mesh_exact_linearized_compact_interior {Q T E H : Type}
    [Fintype Q] [Fintype T] [Fintype E] [Fintype H] [DecidableEq H]
    (D : PhysicalDevelopedRegistry T H) (cell : Q → SpacelikeCell4)
    (M : MeshFaceIncidences Q T E cell D.A)
    (hd : Pairwise (Disjoint on fun q => interior (cell q).S.physicalSimplex))
    (k : ComponentField) (p : Coord → EdgeMetric Coord)
    (hReg : ∀ q i j, (fun x => k x i j)=ᵐ[volume.restrict (cell q).S.physicalSimplex]
      (fun _ => interpolant (cell q).S p (axis i) (axis j)))
    (φ : Coord → ℝ) (hφ : ContDiff ℝ 2 φ ∧ HasCompactSupport φ)
    (interiorSupport : ∀ e : E, Disjoint (tsupport φ)
      (((cell (M.occurrence (.inr e)).1).S.boundaryProperParam (M.occurrence (.inr e)).2).embed
        '' solid 3)) :
    invariantVolumeFactor*weakFlatScalarOn (⋃ q,(cell q).S.physicalSimplex)
        inverseBackground k φ =
      ∑ h : H, 2*D.defect p h*(∫ x, φ x ∂(physicalAnchor D.A (D.ref h)).triangle.measure) := by
  apply mesh_exact_linearized_hinge_formula D cell M hd k p hReg φ hφ.1
  intro e a
  exact ProperParam.testDerivative_zero_of_disjoint _ φ hφ.1 _ (interiorSupport e)

end
end SAQG.Sections.Gravity.ReggeInterpolation
