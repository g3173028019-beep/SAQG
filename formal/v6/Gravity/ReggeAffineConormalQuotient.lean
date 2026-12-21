import Gravity.PhysicalDevelopedTransport

/-! Actual outward face conormals of two affine vertex charts represent
the same oriented ray in the quotient of the shared tetrahedron by its
hinge plane. Their positive multiplier is the ratio of the actual
negative omitted barycentric coefficients. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
noncomputable section
set_option maxHeartbeats 850000

def SpacelikeAffineFacet.outwardLowerCoordinate (F : SpacelikeAffineFacet) (k : Fin 3) : Ref 3 :=
  (-(Real.sqrt (F.gram.det*(F.lowerGram k).det))⁻¹) • F.cofactor k

theorem SpacelikeAffineFacet.outwardLowerCoordinate_apply (F : SpacelikeAffineFacet) (k : Fin 3) :
    F.tangent (F.outwardLowerCoordinate k)=F.outwardLower k := by
  unfold SpacelikeAffineFacet.outwardLowerCoordinate SpacelikeAffineFacet.outwardLower
  rw [map_smul]

theorem SpacelikeAffineFacet.outwardLowerCoordinate_negative (F : SpacelikeAffineFacet) (k : Fin 3) :
    F.outwardLowerCoordinate k k<0 := by
  have hp : 0<Real.sqrt (F.gram.det*(F.lowerGram k).det) :=
    Real.sqrt_pos.mpr (mul_pos F.gramDetPos (F.lowerGram_pos k))
  change (-(Real.sqrt (F.gram.det*(F.lowerGram k).det))⁻¹)*F.cofactor k k<0
  rw [F.cofactor_diag]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hp)) (F.lowerGram_pos k)

theorem SpacelikeAffineFacet.transported_outward_ray_mod_hinge
    (F F' : SpacelikeAffineFacet) (J : Coord→L[ℝ] Coord) (k : Fin 3)
    (sameFacet : ∀ v,F'.tangent v=J (F.tangent v)) :
    ∃ c : ℝ,0<c ∧ ∃ w : Ref 2,
      F'.outwardLower k=c • J (F.outwardLower k)+(F'.lowerProperParam k).tangent w := by
  let u := F.outwardLowerCoordinate k
  let v := F'.outwardLowerCoordinate k
  have hu : u k<0 := F.outwardLowerCoordinate_negative k
  have hv : v k<0 := F'.outwardLowerCoordinate_negative k
  let c := v k/u k
  let b := v-c • u
  have hb : b k=0 := by
    change v k-(v k/u k)*u k=0
    rw [div_mul_cancel₀ _ hu.ne,sub_self]
  have hDrop : k.insertNth 0 (k.removeNth b)=b := by
    simpa only [hb] using Fin.insertNth_self_removeNth k b
  refine ⟨c,div_pos_of_neg_of_neg hv hu,k.removeNth b,?_⟩
  rw [←F'.outwardLowerCoordinate_apply k,←F.outwardLowerCoordinate_apply k]
  change F'.tangent v=c • J (F.tangent u)+F'.tangent (k.insertNth 0 (k.removeNth b))
  rw [hDrop,←sameFacet u,←map_smul,←map_add]
  congr 1
  unfold b
  abel

#print axioms SpacelikeAffineFacet.outwardLowerCoordinate_negative
#print axioms SpacelikeAffineFacet.transported_outward_ray_mod_hinge
end
end SAQG.Sections.Gravity.ReggeInterpolation
