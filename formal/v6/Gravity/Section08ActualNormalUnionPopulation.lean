import Gravity.Section08ActualNormalMeshPopulation
import Mathlib.Topology.Algebra.ContinuousAffineEquiv

/-! From an outer covered convex source patch and inner retained cells,
the actual compatible piecewise-affine vertex transport is injective
where needed and covers the true transformed test support. Pairwise
inner charted interiors are proven disjoint, rather than supplied. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes
open scoped BigOperators Topology NNReal Function
noncomputable section
set_option maxHeartbeats 3950000

def rechartPieceAffineEquiv (S : AffineCell) (Ψ : Coord→Coord) (J : Coord≃L[ℝ] Coord) :
    Coord ≃ᴬ[ℝ] Coord :=
  ((ContinuousAffineEquiv.constVAdd ℝ Coord (-S.base)).trans J.toContinuousAffineEquiv).trans
    (ContinuousAffineEquiv.constVAdd ℝ Coord (Ψ S.base))

theorem rechartPieceAffineEquiv_apply (S : AffineCell) (Ψ : Coord→Coord) (J : Coord≃L[ℝ] Coord)
    (eq : (J : Coord→L[ℝ] Coord)=S.vertexJacobian Ψ) (x : Coord) :
    rechartPieceAffineEquiv S Ψ J x=rechartAffinePiece S Ψ x := by
  change Ψ S.base+J (-S.base+x)=Ψ S.base+S.vertexJacobian Ψ (x-S.base)
  rw [show -S.base+x=x-S.base by abel]
  exact congrArg (fun z=>Ψ S.base+z) (congrArg (fun M : Coord→L[ℝ] Coord=>M (x-S.base)) eq)

theorem actual_same_vertex_image_and_interior (S T : AffineCell) (hS : 0<S.h) (Ψ : Coord→Coord)
    (J : Coord≃L[ℝ] Coord) (Jx : (J : Coord→L[ℝ] Coord)=S.vertexJacobian Ψ)
    (V : ∀ j,T.vertex j=Ψ (S.vertex j)) :
    T.physicalSimplex=rechartAffinePiece S Ψ '' S.physicalSimplex ∧
    interior T.physicalSimplex=rechartAffinePiece S Ψ '' interior S.physicalSimplex := by
  let e := rechartPieceAffineEquiv S Ψ J
  have eV : ∀ j,e (S.vertex j)=T.vertex j := fun j=>
    (rechartPieceAffineEquiv_apply S Ψ J Jx _).trans ((rechartAffinePiece_originalVertex S hS Ψ j).trans (V j).symm)
  have emap : T.physicalSimplex=e '' S.physicalSimplex := by
    rw [T.physicalSimplex_eq_registeredHull,S.physicalSimplex_eq_registeredHull]
    have ec : e '' convexHull ℝ (Set.range S.vertex)=convexHull ℝ (e '' Set.range S.vertex) :=
      e.toAffineEquiv.toAffineMap.image_convexHull _
    rw [ec]
    congr 1
    ext y
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨S.vertex j,⟨j,rfl⟩,eV j⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨j,(eV j).symm⟩
  have E : (e : Coord→Coord)=rechartAffinePiece S Ψ := funext (rechartPieceAffineEquiv_apply S Ψ J Jx)
  constructor
  · simpa only [E] using emap
  · rw [emap]
    have H := (e.toHomeomorph.image_interior S.physicalSimplex).symm
    change interior ((e : Coord→Coord) '' S.physicalSimplex)=(e : Coord→Coord) '' interior S.physicalSimplex at H
    exact H.trans (congrArg (fun f : Coord→Coord=>f '' interior S.physicalSimplex) E)

variable {I J : Type} [Finite I]

theorem original_actual_normal_union_contains_test_and_gives_disjoint_interiors
    (S : I→AffineCell) (T : J→AffineCell) (i : J↪I) (Ψ : Coord→Coord)
    (K X : Set Coord) (cv : Convex ℝ K) (d : ℝ≥0) (hd : d<1)
    (ε ρ a : ℝ) (_ha : 0≤a) (hε : 0≤ε) (hρ : 0≤ρ)
    (fit : ((d:ℝ)+ε)*a≤(1-(d:ℝ))*ρ)
    (hS : ∀ l,0<(S l).h) (size : ∀ l,(S l).h≤a)
    (oldDisjoint : Pairwise (Disjoint on fun v=>interior (S v).physicalSimplex))
    (outerCover : ∀ x∈K,∃ v,x∈(S v).physicalSimplex)
    (inside : ∀ j,(S (i j)).physicalSimplex⊆K)
    (faces : ∀ v w x,x∈(S v).physicalSimplex→x∈(S w).physicalSimplex→
      x∈convexHull ℝ (Set.range (S v).vertex∩Set.range (S w).vertex))
    (drift : ∀ l,‖(S l).vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord‖≤(d:ℝ))
    (vertex : ∀ j k,(T j).vertex k=Ψ ((S (i j)).vertex k))
    (cover : ∀ x∈X,closedBall x ρ⊆⋃ j,(S (i j)).physicalSimplex)
    (residual : ∀ j,∀ x∈(S (i j)).physicalSimplex,
      ‖Ψ x-Ψ (S (i j)).base-(x-(S (i j)).base)‖≤ε*‖x-(S (i j)).base‖) :
    (Ψ '' X⊆⋃ j,(T j).physicalSimplex) ∧ Pairwise (Disjoint on fun j=>interior (T j).physicalSimplex) := by
  have dd : (d:ℝ)<1 := by exact_mod_cast hd
  obtain ⟨F,Fgeom,inj,cLip⟩ := original_affine_recharted_mesh_injective S Ψ K cv
    (ContinuousLinearMap.id ℝ Coord) 1 d dd d.2 (fun _=>by simp) outerCover hS faces drift
  have affineImages (j : J) : (T j).physicalSimplex=F '' (S (i j)).physicalSimplex ∧
      interior (T j).physicalSimplex=F '' interior (S (i j)).physicalSimplex := by
    obtain ⟨L,law,_⟩ := exists_equiv_of_linear_lower ((S (i j)).vertexJacobian Ψ) (1-(d:ℝ)) (sub_pos.mpr dd)
      (linear_norm_lower_of_close _ (ContinuousLinearMap.id ℝ Coord) 1 d (drift (i j)) (fun _=>by simp))
    have G := actual_same_vertex_image_and_interior (S (i j)) (T j) (hS _) Ψ L law (vertex j)
    exact ⟨G.1.trans (Set.image_congr fun _ h=>(Fgeom (i j) _ h).symm),
      G.2.trans (Set.image_congr fun _ h=>(Fgeom (i j) _ (interior_subset h)).symm)⟩
  have b (v : I) (x y : Coord) (hx : x∈(S v).physicalSimplex) (hy : y∈(S v).physicalSimplex) :
      ‖(F y-y)-(F x-x)‖≤(d:ℝ)*‖y-x‖ := by
    have E : (F y-y)-(F x-x)=((S v).vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord) (y-x) := by
      rw [Fgeom v y hy,Fgeom v x hx]
      unfold rechartAffinePiece
      rw [show ((S v).vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord) (y-x)=
        (S v).vertexJacobian Ψ (y-x)-(y-x) from rfl]
      simp only [map_sub]
      abel
    rw [E]
    exact (((S v).vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (drift v) (norm_nonneg _))
  have global (x y : Coord) (hx : x∈K) (hy : y∈K) :
      ‖(F y-y)-(F x-x)‖≤(d:ℝ)*‖y-x‖ :=
    finite_closed_cover_global_pair_bound K cv (fun l=>(S l).physicalSimplex)
      (fun l=>(S l).physicalSimplex_compact.isClosed) outerCover (fun x=>F x-x) d d.2 b x y hx hy
  have accuracy (x : Coord) (hx : x∈X) : dist (Ψ x) (F x)≤(1-(d:ℝ))*ρ := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cover x hx (mem_closedBall_self hρ))
    let A := S (i j)
    have bx : ‖x-A.base‖≤a := (mem_closedBall_iff_norm.mp (A.simplex_subset_ball
      ((A.physicalSimplex_eq_registeredHull) ▸ hj))).trans (size _)
    rw [dist_eq_norm,Fgeom (i j) x hj]
    have E : Ψ x-rechartAffinePiece A Ψ x=
      (Ψ x-Ψ A.base-(x-A.base))-((A.vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord) (x-A.base)) := by
      unfold rechartAffinePiece
      rw [show (A.vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord) (x-A.base)=
        A.vertexJacobian Ψ (x-A.base)-(x-A.base) from rfl]
      abel
    rw [E]
    refine (norm_sub_le _ _).trans ((add_le_add (residual j x hj)
      ((((A.vertexJacobian Ψ)-ContinuousLinearMap.id ℝ Coord).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (drift (i j)) (norm_nonneg _)))).trans ?_)
    exact ((add_le_add (mul_le_mul_of_nonneg_left bx hε) (mul_le_mul_of_nonneg_left bx d.2)).trans_eq
      (by rw [add_mul,add_comm]; rfl)).trans fit
  constructor
  · apply true_chart_test_support_covered_by_actual_affine_mesh (fun j=>S (i j)) T F Ψ X ρ hρ d hd
      (fun j=>(affineImages j).1) cover accuracy
    intro x hx y hy z hz
    rw [dist_eq_norm,dist_eq_norm]
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cover x hx hy)
    obtain ⟨k,hk⟩ := mem_iUnion.mp (cover x hx hz)
    exact global z y (inside k hk) (inside j hj)
  · intro j k ne
    change Disjoint (interior (T j).physicalSimplex) (interior (T k).physicalSimplex)
    rw [(affineImages j).2,(affineImages k).2]
    apply Set.disjoint_left.mpr
    rintro y ⟨x,hx,eq⟩ ⟨z,hz,eq'⟩
    have E := inj (inside j (interior_subset hx)) (inside k (interior_subset hz)) (eq.trans eq'.symm)
    exact (Set.disjoint_left.mp (oldDisjoint (fun e=>ne (i.injective e)))) hx (E.symm ▸ hz)

#print axioms rechartPieceAffineEquiv_apply
#print axioms actual_same_vertex_image_and_interior
#print axioms original_actual_normal_union_contains_test_and_gives_disjoint_interiors
end
end SAQG.Sections.Gravity.ReggeInterpolation
