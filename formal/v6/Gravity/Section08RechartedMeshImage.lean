import Gravity.Section08RechartedMeshInjective

/-! Exact transported simplex images and all common intersections for
the actual compatible same-vertex change of mesh. No charted angle or
weak limit is assumed here. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes
open scoped Topology
noncomputable section
set_option maxHeartbeats 1350000

theorem physical_rechart_cell_is_actual_affine_image (S : AffineCell) (Ψ : Coord→Coord)
    (J : Coord≃L[ℝ] Coord) (K : ℝ) (hK : 0<K) (hNorm : ‖(J : Coord→L[ℝ] Coord)‖≤K)
    (hExact : (J : Coord→L[ℝ] Coord)=S.vertexJacobian Ψ) :
    (S.transportCell Ψ J K hK hNorm).physicalSimplex=
      rechartAffinePiece S Ψ '' S.physicalSimplex := by
  have E (s : Coord) :
      (S.transportCell Ψ J K hK hNorm).chartMap s=rechartAffinePiece S Ψ (S.chartMap s) := by
    change Ψ S.base+(K*S.h) • rescalingEquiv K hK (J (S.frame s))=_
    rw [rescalingEquiv_apply,smul_smul,show K*S.h*K⁻¹=S.h by field_simp [hK.ne']]
    unfold rechartAffinePiece AffineCell.chartMap
    have A : S.base+S.physicalLinear s-S.base=S.physicalLinear s := by abel
    rw [A,←hExact]
    change Ψ S.base+S.h • J (S.frame s)=Ψ S.base+J (S.h • S.frame s)
    rw [map_smul]
  unfold AffineCell.physicalSimplex
  rw [Set.image_image]
  exact congrArg (fun f : Coord→Coord=>f '' solid 4) (funext E)

theorem original_recharted_cells_exact_face_preservation {I : Type} [Finite I]
    (S : I→AffineCell) (Ψ : Coord→Coord) (K : Set Coord) (hK : Convex ℝ K)
    (L : Coord→L[ℝ] Coord) (d a C B : ℝ)
    (hd : a<d) (ha : 0≤a) (hC : 0≤C) (hB : 0<B)
    (hL : ∀ v,d*‖v‖≤‖L v‖)
    (cover : ∀ x∈K,∃ i,x∈(S i).physicalSimplex)
    (contained : ∀ i,(S i).physicalSimplex⊆K)
    (hs : ∀ i,0<(S i).h)
    (faces : ∀ i j x,x∈(S i).physicalSimplex → x∈(S j).physicalSimplex →
      x∈convexHull ℝ (Set.range (S i).vertex ∩ Set.range (S j).vertex))
    (drift : ∀ i,‖(S i).vertexJacobian Ψ-L‖≤a)
    (major : ∀ i,‖(S i).vertexJacobian Ψ‖≤B)
    (shape : ∀ i,‖((S i).frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    ∃ F : Coord→Coord, ∃ T : I→AffineCell,
      InjOn F K ∧
      (∀ i j,(T i).vertex j=Ψ ((S i).vertex j)) ∧
      (∀ i,(T i).physicalSimplex=F '' (S i).physicalSimplex) ∧
      (∀ i j,(T i).physicalSimplex ∩ (T j).physicalSimplex=
        F '' ((S i).physicalSimplex ∩ (S j).physicalSimplex)) ∧
      (∀ i,‖((T i).frame.symm : Coord→L[ℝ] Coord)‖≤C*(1/(d-a))*B) := by
  obtain ⟨F,hF,inj,_⟩ := original_affine_recharted_mesh_injective S Ψ K hK L d a hd ha hL
    cover hs faces drift
  have X (i : I) := exists_equiv_of_linear_lower ((S i).vertexJacobian Ψ) (d-a)
    (sub_pos.mpr hd) (linear_norm_lower_of_close _ L d a (drift i) hL)
  choose J J₀ J₁ using X
  have N (i : I) : ‖(J i : Coord→L[ℝ] Coord)‖≤B := by rw [J₀ i]; exact major i
  let T := fun i=>(S i).transportCell Ψ (J i) B hB (N i)
  have EI (i : I) : (T i).physicalSimplex=F '' (S i).physicalSimplex :=
    (physical_rechart_cell_is_actual_affine_image (S i) Ψ (J i) B hB (N i) (J₀ i)).trans
      (Set.image_congr (fun _ h=>(hF i _ h).symm))
  refine ⟨F,T,inj,fun i j=>(S i).transportCell_vertex Ψ (J i) B hB (N i) (hs i) (J₀ i) j,EI,
    ?_,fun i=>(S i).transportCell_inverse_bound Ψ (J i) B C (1/(d-a)) hB hC
      (by positivity : 0≤1/(d-a)) (N i) (J₁ i) (shape i)⟩
  intro i j
  rw [EI i,EI j,inj.image_inter (contained i) (contained j)]

#print axioms physical_rechart_cell_is_actual_affine_image
#print axioms original_recharted_cells_exact_face_preservation
end
end SAQG.Sections.Gravity.ReggeInterpolation
