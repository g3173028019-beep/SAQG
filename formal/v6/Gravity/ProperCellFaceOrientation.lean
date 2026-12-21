import Gravity.ProperCellBoundaryAll

/-! For actual adjacent 4-D cells, the two proper outward normals are
forced to be opposite by the omitted-vertex side test. This is a
geometrical orientation test, not an assumed equality of fluxes. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes 
open scoped BigOperators ContDiff
noncomputable section

theorem AffineCell.outwardLower_perp (S : AffineCell) (k : Fin 4) (u : Ref 3) :
    flatPair (S.outwardLorentzLower k) ((S.lowerProperParam k).tangent u)=0 := by
  rw [flatPair_comm,AffineCell.outwardLorentzLower,map_smul]
  change (-(Real.sqrt (-S.fullGram.det*(S.lowerFaceGram k).det))⁻¹) •
    flatPair (S.physicalLinear (k.insertNth 0 u)) (S.physicalLinear (S.lowerFaceCofactor k))=0
  rw [S.lowerFaceCofactor_pair]
  simp

theorem AffineCell.lower_apex_outward_pair (S : AffineCell) (k : Fin 4)
    (h : 0<S.h) (hF : 0<(S.lowerFaceGram k).det) :
    0<flatPair (S.outwardLorentzLower k) (S.physicalLinear (refAxis k)) := by
  rw [flatPair_comm,AffineCell.outwardLorentzLower,map_smul,S.lowerFaceCofactor_pair]
  rw [show refAxis k k=1 by simp [refAxis],mul_one]
  change 0<(-(Real.sqrt (-S.fullGram.det*(S.lowerFaceGram k).det))⁻¹)*S.fullGram.det
  have hp := Real.sqrt_pos.mpr (mul_pos (neg_pos.mpr (S.fullGram_det_neg h)) hF)
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.mpr hp)) (S.fullGram_det_neg h)

def AffineCell.boundaryApexVector (S : AffineCell) : Vtx → Coord
  | none => (S.rebaseCell (lowerCapSwap 3 0)).physicalLinear (refAxis 0)
  | some k => S.physicalLinear (refAxis k)

theorem AffineCell.chartMap_reference_vertex (S : AffineCell) (i : Vtx) :
    S.chartMap (simplexRefVertex i)=S.vertex i := by
  rw [reference_vertex4_eq]
  rfl

theorem AffineCell.lower_apex_is_vertex_difference (S : AffineCell) (k : Fin 4) :
    S.boundaryApexVector (some k)=S.vertex (some k)-S.vertex none := by
  change S.physicalLinear (refAxis k)=_
  rw [←S.chartMap_reference_vertex,←S.chartMap_reference_vertex]
  change S.physicalLinear (refAxis k)=S.chartMap (refAxis k)-S.chartMap 0
  simp [AffineCell.chartMap]

theorem AffineCell.cap_apex_is_vertex_difference (S : AffineCell) :
    S.boundaryApexVector none=S.vertex none-S.vertex (some 0) := by
  let σ : Equiv.Perm Vtx := lowerCapSwap 3 0
  let R := S.rebaseCell σ
  have h1 : σ.symm none=some 0 := by simp [σ,lowerCapSwap]
  have h2 : σ.symm (some 0)=none := by simp [σ,lowerCapSwap]
  calc
    S.boundaryApexVector none=R.boundaryApexVector (some 0) := rfl
    _ = R.vertex (some 0)-R.vertex none := R.lower_apex_is_vertex_difference 0
    _ = S.vertex none-S.vertex (some 0) := by
      rw [←R.chartMap_reference_vertex,←R.chartMap_reference_vertex]
      change (S.rebaseCell σ).chartMap (simplexRefVertex (some 0))-
        (S.rebaseCell σ).chartMap (simplexRefVertex none)=_
      rw [S.rebase_chartMap,S.rebase_chartMap,rebase_reference_vertex,rebase_reference_vertex,h1,h2,
        S.chartMap_reference_vertex,S.chartMap_reference_vertex]

theorem AffineCell.boundary_normal_unit (S : AffineCell) (h : 0<S.h)
    (hK : ∀ k, 0<(S.lowerFaceGram k).det)
    (hcap : 0<((S.rebaseCell (lowerCapSwap 3 0)).lowerFaceGram 0).det) (j : Vtx) :
    flatPair (S.boundaryOutward j) (S.boundaryOutward j)= -1 := by
  cases j with
  | none => exact (S.rebaseCell (lowerCapSwap 3 0)).outwardLorentzLower_unit 0 h hcap
  | some k => exact S.outwardLorentzLower_unit k h (hK k)

theorem AffineCell.boundary_normal_perp (S : AffineCell) (j : Vtx) (u : Ref 3) :
    flatPair (S.boundaryOutward j) ((S.boundaryProperParam j).tangent u)=0 := by
  cases j with
  | none => exact (S.rebaseCell (lowerCapSwap 3 0)).outwardLower_perp 0 u
  | some k => exact S.outwardLower_perp k u

theorem AffineCell.boundary_apex_pair (S : AffineCell) (h : 0<S.h)
    (hK : ∀ k, 0<(S.lowerFaceGram k).det)
    (hcap : 0<((S.rebaseCell (lowerCapSwap 3 0)).lowerFaceGram 0).det) (j : Vtx) :
    0<flatPair (S.boundaryOutward j) (S.boundaryApexVector j) := by
  cases j with
  | none => exact (S.rebaseCell (lowerCapSwap 3 0)).lower_apex_outward_pair 0 h hcap
  | some k => exact S.lower_apex_outward_pair k h (hK k)

theorem properFace_tangent_perp_match {n : ℕ} (P Q : ProperParam n)
    (σ : Equiv.Perm (Option (Fin n))) (hv : ∀ j,Q.vertex j=P.vertex (σ j)) (v : Coord) :
    (∀ u, flatPair v (Q.tangent u)=0) → ∀ u, flatPair v (P.tangent u)=0 := by
  intro h u
  rw [←P.same_vertices_rebased Q σ hv]
  exact h (rebaseLinear σ u)

theorem normal_is_signed (F : SpacelikeAffineFacet) (n o : Coord)
    (nn : flatPair n n= -1) (oo : flatPair o o= -1)
    (nP : ∀ w, flatPair n (F.tangent w)=0) (oP : ∀ w, flatPair o (F.tangent w)=0) :
    o=n ∨ o= -n := by
  obtain ⟨t,w,he⟩ := normal_tetrahedron_span F n nn nP o
  have hh := oP w
  rw [he,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,nP,smul_zero,zero_add] at hh
  have hW : w=0 := by
    by_contra hn
    have hW : 0<flatPair (F.tangent w) (F.tangent w) := F.spacelike w hn
    rw [hh] at hW
    exact (lt_irrefl 0) hW
  simp only [hW,map_zero,add_zero] at he
  simp only [he,map_smul,LinearMap.smul_apply,smul_eq_mul,nn,mul_neg_one] at oo
  have ht : t^2=1 := by nlinarith
  have hT : t=1 ∨ t= -1 := by
    have h' : t^2=(1:ℝ)^2 := by simpa using ht
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h'
  rcases hT with ht|ht
  · left; simpa [ht] using he
  · right; simpa [ht] using he

theorem AffineCell.outwardNormal_from_apex (S : AffineCell) (j : Vtx) (h : 0<S.h)
    (hK : ∀ k, 0<(S.lowerFaceGram k).det)
    (hcap : 0<((S.rebaseCell (lowerCapSwap 3 0)).lowerFaceGram 0).det)
    (F : SpacelikeAffineFacet) (n : Coord) (nn : flatPair n n= -1)
    (nP : ∀ w, flatPair n (F.tangent w)=0)
    (σ : Equiv.Perm FacetLabel)
    (hMatch : ∀ i,(S.boundaryProperParam j).vertex i=F.toProperParam.vertex (σ i)) :
    (flatPair n (S.boundaryApexVector j)>0 → S.boundaryOutward j=n) ∧
      (flatPair n (S.boundaryApexVector j)<0 → S.boundaryOutward j= -n) := by
  have oP := properFace_tangent_perp_match F.toProperParam (S.boundaryProperParam j)
    σ hMatch (S.boundaryOutward j) (S.boundary_normal_perp j)
  have hsign := normal_is_signed F n (S.boundaryOutward j) nn
    (S.boundary_normal_unit h hK hcap j) nP oP
  have hpos := S.boundary_apex_pair h hK hcap j
  constructor
  · intro hp
    rcases hsign with hh|hh
    · exact hh
    · rw [hh,map_neg,LinearMap.neg_apply,neg_pos] at hpos
      exact (not_lt_of_ge hp.le hpos).elim
  · intro hp
    rcases hsign with hh|hh
    · rw [hh] at hpos
      exact (not_lt_of_ge hp.le hpos).elim
    · exact hh

end
end SAQG.Sections.Gravity.ReggeInterpolation
