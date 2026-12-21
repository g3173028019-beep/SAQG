import Gravity.ReggeAffineConormalQuotient

/-! The actual physical spacelike outward conormal scales the missing
normalized facet spoke by the square root of a hinge/facet determinant
ratio. Bounds on this scaling can therefore be stated on primitive
facet and hinge Gram determinants, not on a marked angle or its jet. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000

theorem SpacelikeAffineFacet.outwardLowerCoordinate_sq_mul_det
    (F : SpacelikeAffineFacet) (k : Fin 3) :
    (F.outwardLowerCoordinate k k)^2*F.gram.det=(F.lowerGram k).det := by
  let V := F.gram.det
  let H := (F.lowerGram k).det
  have hV : 0<V := F.gramDetPos
  have hH : 0<H := F.lowerGram_pos k
  have hs : (Real.sqrt (V*H))^2=V*H := Real.sq_sqrt (mul_nonneg hV.le hH.le)
  have he : F.outwardLowerCoordinate k k=-(Real.sqrt (V*H))⁻¹*H := by
    change -(Real.sqrt (V*H))⁻¹*F.cofactor k k=_
    rw [F.cofactor_diag]
  rw [he]
  change (-(Real.sqrt (V*H))⁻¹ * H)^2*V=H
  rw [mul_pow,neg_sq,inv_pow,hs]
  field_simp [hV.ne',hH.ne']

theorem SpacelikeAffineFacet.normalizedOutwardCoefficient_sq
    (F : SpacelikeAffineFacet) (k : Fin 3) (a : ℝ) (ha : a≠0) :
    (a*F.outwardLowerCoordinate k k)^2=((F.lowerGram k).det/a^4)/(F.gram.det/a^6) := by
  have hV := F.gramDetPos.ne'
  have he := F.outwardLowerCoordinate_sq_mul_det k
  have hs : (F.outwardLowerCoordinate k k)^2=(F.lowerGram k).det/F.gram.det :=
    (eq_div_iff hV).2 he
  rw [mul_pow,hs]
  field_simp [ha,hV]

theorem SpacelikeAffineFacet.normalizedOutwardCoefficient_sq_bounds
    (F : SpacelikeAffineFacet) (k : Fin 3) (a mH CH mV CV : ℝ) (ha : a≠0)
    (hmH : 0≤mH) (hCH : 0≤CH) (hmV : 0<mV)
    (hHlo : mH≤(F.lowerGram k).det/a^4) (hHhi : (F.lowerGram k).det/a^4≤CH)
    (hVlo : mV≤F.gram.det/a^6) (hVhi : F.gram.det/a^6≤CV) :
    mH/CV≤(a*F.outwardLowerCoordinate k k)^2 ∧
      (a*F.outwardLowerCoordinate k k)^2≤CH/mV := by
  rw [F.normalizedOutwardCoefficient_sq k a ha]
  have hV : 0<F.gram.det/a^6 := hmV.trans_le hVlo
  constructor
  · calc
      mH/CV ≤ mH/(F.gram.det/a^6) := div_le_div_of_nonneg_left hmH hV hVhi
      _≤_ := div_le_div_of_nonneg_right hHlo hV.le
  · calc
      _ ≤ CH/(F.gram.det/a^6) := div_le_div_of_nonneg_right hHhi hV.le
      _ ≤ CH/mV := div_le_div_of_nonneg_left hCH hmV hVlo

theorem SpacelikeAffineFacet.outwardLower_eq_normalized_spoke_mod_hinge
    (F : SpacelikeAffineFacet) (k : Fin 3) (a : ℝ) (ha : a≠0) :
    ∃ w : Ref 2,F.outwardLower k=
      (a*F.outwardLowerCoordinate k k) • (a⁻¹ • F.tangent (refAxis k))+
        (F.lowerProperParam k).tangent w := by
  let u := F.outwardLowerCoordinate k
  let b := u-u k • refAxis k
  have hb : b k=0 := by simp [b,refAxis]
  have hDrop : k.insertNth 0 (k.removeNth b)=b := by
    simpa only [hb] using Fin.insertNth_self_removeNth k b
  refine ⟨k.removeNth b,?_⟩
  rw [←F.outwardLowerCoordinate_apply,smul_smul]
  change F.tangent u=(a*u k*a⁻¹) • F.tangent (refAxis k)+F.tangent (k.insertNth 0 (k.removeNth b))
  rw [show a*u k*a⁻¹=u k by field_simp [ha],hDrop,←map_smul,←map_add]
  congr 1
  dsimp [b]
  abel

#print axioms SpacelikeAffineFacet.outwardLowerCoordinate_sq_mul_det
#print axioms SpacelikeAffineFacet.normalizedOutwardCoefficient_sq
#print axioms SpacelikeAffineFacet.normalizedOutwardCoefficient_sq_bounds
#print axioms SpacelikeAffineFacet.outwardLower_eq_normalized_spoke_mod_hinge
end
end SAQG.Sections.Gravity.ReggeInterpolation
