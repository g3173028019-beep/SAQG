import Gravity.ReggeActualWedgeSpokeRegistration
import Gravity.ReggePhysicalDeterminantTube

/-! Actual physical 2D/3D/4D Gram margins for a wedge: the 3D minors
equal the hinge determinant because the true conormals are unit and
hinge-orthogonal, while the 4D margin follows from registered vertex
shape and the two normalized physical conormal coefficients. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000

def PhysicalNormalPlane.flatNormalizedWedgeGram (P : PhysicalNormalPlane)
    (S : AffineCell) (a : ℝ) (u v : NVec ℝ) : WedgeGram :=
  normalizedPhysicalGram S a (normalizedWedgeFrame P a u v) ((a^2)⁻¹ • S.flatSquaredEdge)

theorem PhysicalNormalPlane.flatNormalizedWedgeGram_apply (P : PhysicalNormalPlane)
    (S : AffineCell) (a : ℝ) (ha : a≠0) (hS : 0<S.h) (u v : NVec ℝ) (i j : Fin 4) :
    P.flatNormalizedWedgeGram S a u v i j =
      flatPair (normalizedWedgeFrame P a u v i) (normalizedWedgeFrame P a u v j) := by
  rw [PhysicalNormalPlane.flatNormalizedWedgeGram,normalizedPhysicalGram_apply,
    smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ha),one_smul,metricFromSquaredEdges_flat S hS]

theorem PhysicalNormalPlane.flatNormalizedWedgeGram_tangent_det (P : PhysicalNormalPlane)
    (S : AffineCell) (a : ℝ) (ha : a≠0) (hS : 0<S.h) (u v : NVec ℝ) :
    wedgeTangentDet (P.flatNormalizedWedgeGram S a u v)=P.triangle.gram.det/a^4 := by
  let w := normalizedWedgeFrame P a u v
  have h₀ : w 0=a⁻¹ • P.triangle.tangent (refAxis 0) := rfl
  have h₁ : w 1=a⁻¹ • P.triangle.tangent (refAxis 1) := rfl
  have hflat (t : ℝ) (x y : Coord) :
      flatPair (t • x) (t • y)=t^2*flatPair x y := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  rw [Matrix.det_fin_two]
  unfold wedgeTangentDet
  simp only [P.flatNormalizedWedgeGram_apply S a ha hS u v]
  change flatPair (w 0) (w 0)*flatPair (w 1) (w 1)-(flatPair (w 0) (w 1))^2=_
  simp only [h₀,h₁,hflat,P.triangle.gram_apply,←flatPair_apply]
  rw [flatPair_comm (P.triangle.tangent (refAxis 1)) (P.triangle.tangent (refAxis 0))]
  field_simp [ha]

theorem PhysicalNormalPlane.flatNormalizedWedgeGram_packet (P : PhysicalNormalPlane)
    (S : AffineCell) (a : ℝ) (ha : a≠0) (hS : 0<S.h) (u v : NVec ℝ) :
    wedgeNormalPacket (P.flatNormalizedWedgeGram S a u v)=(eta u u,eta v v,eta u v) := by
  let w := normalizedWedgeFrame P a u v
  have h₀ : w 0=a⁻¹ • P.triangle.tangent (refAxis 0) := rfl
  have h₁ : w 1=a⁻¹ • P.triangle.tangent (refAxis 1) := rfl
  have h₂ : w 2=P.physical u := rfl
  have h₃ : w 3=P.physical v := rfl
  let M : WedgeGram := fun i j => flatPair (w i) (w j)
  have e : P.flatNormalizedWedgeGram S a u v=M := by
    funext i j
    exact P.flatNormalizedWedgeGram_apply S a ha hS u v i j
  rw [e]
  simp only [wedgeNormalPacket,wedgeSchur,wedgeScalarSchur,M,h₀,h₁,h₂,h₃,map_smul,LinearMap.smul_apply,
    smul_eq_mul,P.pair_triangle_zero,P.physical_pair,mul_zero,sub_zero,add_zero,zero_div]

theorem actual_flat_wedge_primitive_determinants {P : PhysicalNormalPlane}
    (X Y : PlaneIncidence P) (sameCell : X.after=Y.before)
    (a C μH Cface : ℝ) (ha : 0<a) (hC : 0<C) (hμH : 0<μH) (hCface : 0<Cface)
    (hshape : ‖(X.after.frame.symm : Coord→L[ℝ] Coord)‖≤C) (hRatio : a≤C*X.after.h)
    (hOrient : SignedGramAngle.orientedArea X.ray Y.ray≠0)
    (hH : μH≤P.triangle.gram.det/a^4)
    (facetH : ∀ Z : PlaneIncidence P, (Z=X ∨ Z=Y) →
      μH≤(((Z.A.lowerChart Z.i).lowerGram (lowerLabel Z.i)).det/a^4))
    (facetV : ∀ Z : PlaneIncidence P, (Z=X ∨ Z=Y) →
      (Z.A.lowerChart Z.i).gram.det/a^6≤Cface) :
    let M := P.flatNormalizedWedgeGram X.after a X.ray Y.ray
    μH≤wedgeTangentDet M ∧ μH≤(wedgeFacetMatrix M 2).det ∧ μH≤(wedgeFacetMatrix M 3).det ∧
      (μH/Cface)^2/(1000*(96*C^8)^2)≤-(Matrix.of M).det := by
  intro M
  have hS := X.after_size
  have hdetP : 0<P.triangle.gram.det := by
    have h := hμH.trans_le hH
    by_contra hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (pow_nonneg ha.le 4))) h
  have hT : wedgeTangentDet M=P.triangle.gram.det/a^4 :=
    P.flatNormalizedWedgeGram_tangent_det X.after a ha.ne' hS X.ray Y.ray
  have hMp (i j : Fin 4) : M i j=M j i := by
    dsimp only [M]
    rw [P.flatNormalizedWedgeGram_apply X.after a ha.ne' hS X.ray Y.ray,
      P.flatNormalizedWedgeGram_apply X.after a ha.ne' hS X.ray Y.ray,flatPair_comm]
  have hT' : 0<wedgeTangentDet M := by rw [hT]; exact hμH.trans_le hH
  have hP : wedgeNormalPacket M=(1,1,eta X.ray Y.ray) := by
    dsimp only [M]
    rw [P.flatNormalizedWedgeGram_packet X.after a ha.ne' hS X.ray Y.ray,X.ray_unit,Y.ray_unit]
  have hp₂ : wedgeSchur M 2 2=1 := congrArg Prod.fst hP
  have hp₃ : wedgeSchur M 3 3=1 := congrArg (fun q : WedgePacket => q.2.1) hP
  have hf₂ : (wedgeFacetMatrix M 2).det=wedgeTangentDet M := by
    rw [wedgeFacet_det_eq M hMp 2 hT'.ne',hp₂,mul_one]
  have hf₃ : (wedgeFacetMatrix M 3).det=wedgeTangentDet M := by
    rw [wedgeFacet_det_eq M hMp 3 hT'.ne',hp₃,mul_one]
  obtain ⟨σ,a₀,a₁,b₀,b₁,h₀,h₁,h₂,h₃⟩ := actual_wedge_spoke_rebase X Y a ha.ne' sameCell hdetP.ne' hOrient
  have hCoeff (Z : PlaneIncidence P) (hZ : Z=X ∨ Z=Y) :
      μH/Cface≤(Z.signedNormalizedRayCoefficient a)^2 := by
    rw [Z.signedNormalizedRayCoefficient_sq a ha.ne']
    have hp : 0<(Z.A.lowerChart Z.i).gram.det/a^6 :=
      div_pos (Z.A.lowerChart Z.i).gramDetPos (pow_pos ha _)
    calc
      _≤μH/((Z.A.lowerChart Z.i).gram.det/a^6) := div_le_div_of_nonneg_left hμH.le hp (facetV Z hZ)
      _≤_ := div_le_div_of_nonneg_right (facetH Z hZ) hp.le
  have Gdec := actual_conormal_lorentz_margin_from_normalized_cell X.after σ a C
    (X.signedNormalizedRayCoefficient a) (Y.signedNormalizedRayCoefficient a) a₀ a₁ b₀ b₁
    (μH/Cface) (μH/Cface) (normalizedWedgeFrame P a X.ray Y.ray)
    ha hC.le (by positivity) (by positivity) hshape hRatio
    (hCoeff X (Or.inl rfl)) (hCoeff Y (Or.inr rfl)) h₀ h₁ h₂ h₃
  have hM : Matrix.of M=wedgeGramInFrame backgroundGram (normalizedWedgeFrame P a X.ray Y.ray) :=
    flat_normalized_physical_wedge_Gram_eq_frame P X.after a ha.ne' hS X.ray Y.ray
  refine ⟨by simpa only [hT] using hH,by simpa only [hf₂,hT] using hH,
    by simpa only [hf₃,hT] using hH,?_⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ)<1000*(96*C^8)^2)).2
  rw [hM,mul_comm]
  simpa only [pow_two] using Gdec

#print axioms PhysicalNormalPlane.flatNormalizedWedgeGram_apply
#print axioms PhysicalNormalPlane.flatNormalizedWedgeGram_tangent_det
#print axioms PhysicalNormalPlane.flatNormalizedWedgeGram_packet
#print axioms actual_flat_wedge_primitive_determinants
end
end SAQG.Sections.Gravity.ReggeInterpolation
