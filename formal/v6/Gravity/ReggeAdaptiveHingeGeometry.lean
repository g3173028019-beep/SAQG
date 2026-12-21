import Gravity.ReggeRegisteredMaxHingeOwner
import Gravity.ReggeMovedSharedHinge
import Gravity.ReggeDefectScale

/-! The maximal owner scale is the right local geometric size for a
real registered hinge: every actual triangle point lies in every
incident 4-simplex and its cell ball. The true triangle parameter
tangent has norm at most twice the maximal local cell scale. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Metric AffineStar SimplexStokes
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def ProperParam.affineMap {n : ℕ} (P : ProperParam n) : Ref n→ᵃ[ℝ] Coord where
  toFun := P.embed
  linear := P.tangent.toLinearMap
  map_vadd' p v := by
    change P.base+P.tangent (v+p)=P.tangent v+(P.base+P.tangent p)
    rw [map_add]
    abel

theorem ProperParam.image_solid_eq_vertexHull {n : ℕ} (P : ProperParam n) :
    P.embed '' solid n=convexHull ℝ (range P.vertex) := by
  rw [solid_eq_vertexHull]
  change P.affineMap '' convexHull ℝ (range simplexRefVertex)=_
  rw [P.affineMap.image_convexHull,←range_comp]
  rfl

theorem PlaneIncidence.triangle_in_after_simplex {P : PhysicalNormalPlane}
    (X : PlaneIncidence P) (y : Ref 2) (hy : y∈solid 2) :
    P.triangle.embed y∈X.after.physicalSimplex := by
  rw [X.after.physicalSimplex_eq_registeredHull]
  have hm : P.triangle.embed y∈P.triangle.embed '' solid 2 := ⟨y,hy,rfl⟩
  rw [P.triangle.image_solid_eq_vertexHull] at hm
  exact convexHull_mono (fun x hx => by
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,hj⟩ := X.triangleVertex_in_after i
    exact ⟨j,hj.symm⟩) hm

theorem PlaneIncidence.triangle_in_after_ball {P : PhysicalNormalPlane}
    (X : PlaneIncidence P) (y : Ref 2) (hy : y∈solid 2) :
    P.triangle.embed y∈closedBall X.after.base X.after.h := by
  have hm := X.triangle_in_after_simplex y hy
  rw [X.after.physicalSimplex_eq_registeredHull] at hm
  exact X.after.simplex_subset_ball hm

theorem PlaneIncidence.triangle_tangent_le_two_scale {P : PhysicalNormalPlane}
    (X : PlaneIncidence P) : ‖P.triangle.tangent‖≤2*X.after.h := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) X.after.h_nonneg)
  intro u
  have hSpoke (j : Fin 2) : ‖P.triangle.tangent (refAxis j)‖≤X.after.h := by
    obtain ⟨i,hi⟩ := X.triangleVertex_in_after none
    obtain ⟨k,hk⟩ := X.triangleVertex_in_after (some j)
    rw [←P.triangle.vertex_spoke,hi,hk]
    exact X.after.side_length_le i k
  have he : P.triangle.tangent u=(∑ j : Fin 2,u j • P.triangle.tangent (refAxis j)) := by
    calc
      _=P.triangle.tangent (∑ j : Fin 2,u j • refAxis j) :=
        congrArg P.triangle.tangent (refAxis_sum u).symm
      _=_ := by simp only [map_sum,map_smul]
  rw [he]
  calc
    _≤∑ j : Fin 2,‖u j • P.triangle.tangent (refAxis j)‖ := norm_sum_le _ _
    _≤∑ _ : Fin 2,‖u‖*X.after.h := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm u j) (hSpoke j) (norm_nonneg _) (norm_nonneg _)
    _=2*X.after.h*‖u‖ := by simp; ring

variable {Q T E H : Type} {cell : Q→SpacelikeCell4}

theorem PhysicalDevelopedRegistry.triangle_tangent_le_localHingeScale
    (D : PhysicalDevelopedRegistry T H) (h : H) :
    ‖(physicalAnchor D.A (D.ref h)).triangle.tangent‖≤2*D.localHingeScale h :=
  (D.indexedIncidence h (D.maxIncidentIndex h)).triangle_tangent_le_two_scale

theorem PhysicalDevelopedRegistry.triangle_in_indexed_before_ball
    (D : PhysicalDevelopedRegistry T H) (h : H) (i : Fin (D.walk h).length)
    (y : Ref 2) (hy : y∈solid 2) :
    (physicalAnchor D.A (D.ref h)).triangle.embed y∈
      closedBall (D.indexedIncidence h i).before.base (D.indexedIncidence h i).before.h := by
  let j := (finRotate (D.walk h).length).symm i
  have he : (D.indexedIncidence h j).after=(D.indexedIncidence h i).before := by
    have hr := D.indexedIncidence_matches h j
    simpa only [j,Equiv.apply_symm_apply] using hr
  rw [←he]
  exact (D.indexedIncidence h j).triangle_in_after_ball y hy

theorem MeshFaceIncidences.actualAdaptiveHingeGeometry
    (D : PhysicalDevelopedRegistry T H) (M : MeshFaceIncidences Q T E cell D.A)
    (h : H) (y : Ref 2) (hy : y∈solid 2) (patch : Set Coord) (C U V : ℝ)
    (hC : 0≤C) (hU : 0≤U) (hV : 0≤V)
    (hShape : ∀ q,‖((cell q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (hBall : ∀ e∈D.walk h,
      closedBall (D.A e.1).future.base (D.A e.1).future.h⊆patch ∧
      closedBall (D.A e.1).past.base (D.A e.1).past.h⊆patch)
    (hNormal : ∀ e∈D.walk h,‖(D.A e.1).normal‖≤U)
    (hConormal : ∀ e∈D.walk h,‖(D.A e.1).facet.triangleConormal e.2‖≤V) :
    LocalPhysicalHingeScale D h ((physicalAnchor D.A (D.ref h)).triangle.embed y)
      patch (D.localHingeScale h) C U V := by
  refine ⟨(D.localHingeScale_pos h).le,hC,hU,hV,?_,?_,?_,hBall,hNormal,hConormal⟩
  · intro e he
    obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp he
    have hA := D.indexedAfter_size_le_hingeScale h ⟨i,hi⟩
    have hB := D.indexedBefore_size_le_hingeScale h ⟨i,hi⟩
    rw [D.indexedIncidence_before,hei] at hB
    rw [D.indexedIncidence_after,hei] at hA
    unfold PlaneIncidence.before at hB
    unfold PlaneIncidence.after at hA
    have hFacet : (D.incidence e).A=D.A e.1 := rfl
    cases hSide : (D.incidence e).side with
    | left =>
      simp only [hSide,hFacet] at hA hB
      exact ⟨hA,hB⟩
    | right =>
      simp only [hSide,hFacet] at hA hB
      exact ⟨hB,hA⟩
  · intro e he
    have hF := hShape (M.occurrence (.inl (e.1,true))).1
    have hP := hShape (M.occurrence (.inl (e.1,false))).1
    rw [(M.interior e.1).future_cell] at hF
    rw [(M.interior e.1).past_cell] at hP
    exact ⟨hF,hP⟩
  · intro e he
    obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp he
    have hA := (D.indexedIncidence h ⟨i,hi⟩).triangle_in_after_ball y hy
    have hB := D.triangle_in_indexed_before_ball h ⟨i,hi⟩ y hy
    rw [D.indexedIncidence_before,hei] at hB
    rw [D.indexedIncidence_after,hei] at hA
    unfold PlaneIncidence.before at hB
    unfold PlaneIncidence.after at hA
    have hFacet : (D.incidence e).A=D.A e.1 := rfl
    cases hSide : (D.incidence e).side with
    | left =>
      simp only [hSide,hFacet] at hA hB
      exact ⟨hA,hB⟩
    | right =>
      simp only [hSide,hFacet] at hA hB
      exact ⟨hB,hA⟩

end
end SAQG.Sections.Gravity.ReggeInterpolation
