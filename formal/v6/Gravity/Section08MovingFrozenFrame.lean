import Gravity.ReggeMovedSharedHinge
import Gravity.ReggeRegisteredGeodesicArea
import Mathlib.Topology.Instances.Matrix

/-! A moved common triangle determines one oriented quotient plane, not
a collection of independently chosen wedge frames. Inverse ambient
coordinates are used only on the genuine nonsingular neighborhood. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped BigOperators Topology Matrix
noncomputable section
set_option maxHeartbeats 1300000

abbrev NormalFrameMatrix := Matrix (Fin 4) (Fin 4) ℝ

def physicalHingeFrame (P : PhysicalNormalPlane) (x y : Coord) : NormalFrameMatrix :=
  Matrix.of (fun i j => (![x,y,P.n,P.m] : Fin 4→Coord) j i)

def physicalHingeFrameInv (M : NormalFrameMatrix) : NormalFrameMatrix := M⁻¹

theorem physicalHingeFrame_coordinates (P : PhysicalNormalPlane) (x y : Coord) (q : Fin 4→ℝ) :
    (physicalHingeFrame P x y).mulVec q=q 0 • x+q 1 • y+q 2 • P.n+q 3 • P.m := by
  funext i
  simp [physicalHingeFrame,Matrix.mulVec,dotProduct,Fin.sum_univ_four,mul_comm]

theorem physicalHingeFrame_original_det_ne_zero (P : PhysicalNormalPlane)
    (h : P.triangle.gram.det≠0) :
    (physicalHingeFrame P (P.triangle.tangent (refAxis 0))
      (P.triangle.tangent (refAxis 1))).det≠0 := by
  let x := P.triangle.tangent (refAxis 0)
  let y := P.triangle.tangent (refAxis 1)
  let M := physicalHingeFrame P x y
  have HD : flatPair x x*flatPair y y-(flatPair x y)^2≠0 := by
    have E : P.triangle.gram.det=flatPair x x*flatPair y y-(flatPair x y)^2 := by
      rw [Matrix.det_fin_two]
      simp only [ProperParam.gram_apply,←flatPair_apply,x,y]
      rw [flatPair_comm (P.triangle.tangent (refAxis 1)) (P.triangle.tangent (refAxis 0)),pow_two]
    rwa [E] at h
  have K (q : Fin 4→ℝ) (hq : M.mulVec q=0) : q=0 := by
    have E : q 0 • x+q 1 • y+q 2 • P.n+q 3 • P.m=0 :=
      (physicalHingeFrame_coordinates P x y q).symm.trans hq
    have NE := congrArg (flatPair P.n) E
    have ME := congrArg (flatPair P.m) E
    have hmn : flatPair P.m P.n=0 := (flatPair_comm _ _).trans P.nm
    have h2 : q 2=0 := by
      simp only [map_add,map_smul,smul_eq_mul,map_zero,x,y,P.ntri,P.nn,P.nm,mul_zero,add_zero,zero_add,mul_neg_one] at NE
      linarith
    have h3 : q 3=0 := by
      simp only [map_add,map_smul,smul_eq_mul,map_zero,x,y,P.mtri,P.mm,hmn,mul_zero,add_zero,zero_add,mul_one] at ME
      exact ME
    simp only [h2,h3,zero_smul,add_zero] at E
    have X := congrArg (flatPair x) E
    have Y := congrArg (flatPair y) E
    simp only [map_add,map_smul,smul_eq_mul,map_zero] at X Y
    rw [flatPair_comm y x] at Y
    have B0 : q 0 * (flatPair x x*flatPair y y-(flatPair x y)^2)=0 := by
      linear_combination (flatPair y y)*X-(flatPair x y)*Y
    have B1 : q 1 * (flatPair x x*flatPair y y-(flatPair x y)^2)=0 := by
      linear_combination (flatPair x x)*Y-(flatPair x y)*X
    have h0 := (mul_eq_zero.mp B0).resolve_right HD
    have h1 := (mul_eq_zero.mp B1).resolve_right HD
    funext j
    fin_cases j <;> assumption
  have J : Function.Injective M.mulVec := by
    intro a b h
    apply sub_eq_zero.mp
    apply K
    rw [Matrix.mulVec_sub,h,sub_self]
  exact ((M.isUnit_iff_isUnit_det).mp (Matrix.mulVec_injective_iff_isUnit.mp J)).ne_zero

theorem physicalHingeFrameLocallyContinuous (P : PhysicalNormalPlane)
    (x y : ℝ→Coord) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t=>physicalHingeFrame P (x t) (y t)) := by
  refine continuous_matrix fun i j=> ?_
  fin_cases j
  · exact (continuous_apply i).comp hx
  · exact (continuous_apply i).comp hy
  · exact continuous_const
  · exact continuous_const

theorem physicalHingeFrameInv_continuousAt (M : ℝ→NormalFrameMatrix)
    (hc : Continuous M) (t : ℝ) (hd : (M t).det≠0) :
    ContinuousAt (fun s=>physicalHingeFrameInv (M s)) t := by
  have c : ContinuousAt Ring.inverse (M t).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd
  exact (continuousAt_matrix_inv (M t) c).comp hc.continuousAt

def projectedHingeCoordinates (P : PhysicalNormalPlane) (x y z : Coord) : NVec ℝ :=
  let c := (physicalHingeFrameInv (physicalHingeFrame P x y)).mulVec z
  ⟨c 2,c 3⟩

theorem projectedHingeCoordinates_original (P : PhysicalNormalPlane)
    (h : P.triangle.gram.det≠0) (v : NVec ℝ) :
    projectedHingeCoordinates P (P.triangle.tangent (refAxis 0))
      (P.triangle.tangent (refAxis 1)) (P.physical v)=v := by
  let x := P.triangle.tangent (refAxis 0)
  let y := P.triangle.tangent (refAxis 1)
  let M := physicalHingeFrame P x y
  let q : Fin 4→ℝ := ![0,0,v.time,v.axis]
  have E : M.mulVec q=P.physical v := by
    rw [physicalHingeFrame_coordinates]
    simp [q,PhysicalNormalPlane.physical]
  have e : (physicalHingeFrameInv M).mulVec (P.physical v)=q := by
    rw [←E,Matrix.mulVec_mulVec]
    have U : IsUnit M.det := isUnit_iff_ne_zero.mpr (physicalHingeFrame_original_det_ne_zero P h)
    change (M⁻¹*M).mulVec q=q
    rw [Matrix.nonsing_inv_mul _ U,Matrix.one_mulVec]
  change (⟨(physicalHingeFrameInv M).mulVec (P.physical v) 2,
    (physicalHingeFrameInv M).mulVec (P.physical v) 3⟩ : NVec ℝ)=v
  rw [e]
  cases v
  rfl

def physicalHingeProjection (G : LinearMap.BilinForm ℝ Coord) (x y : Coord) : Coord →ₗ[ℝ] Coord :=
  LinearMap.id -
    (((tangentPairDet G x y)⁻¹ • ((G y y) • G x - (G x y) • G y)).smulRight x) -
    (((tangentPairDet G x y)⁻¹ • ((G x x) • G y - (G x y) • G x)).smulRight y)

theorem physicalHingeProjection_apply (G : LinearMap.BilinForm ℝ Coord) (x y z : Coord) :
    physicalHingeProjection G x y z=projectedNormal G x y z := by
  simp only [physicalHingeProjection,projectedNormal,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.smulRight_apply,LinearMap.smul_apply,div_eq_mul_inv,smul_eq_mul]
  rw [← mul_comm (tangentPairDet G x y)⁻¹,← mul_comm (tangentPairDet G x y)⁻¹]

theorem projectedNormal_tangents (G : LinearMap.BilinForm ℝ Coord) (hG : ∀ x y,G x y=G y x)
    (x y : Coord) (hd : tangentPairDet G x y≠0) :
    projectedNormal G x y x=0 ∧ projectedNormal G x y y=0 := by
  constructor
  · unfold projectedNormal
    rw [hG y x,show G y y*G x x-G x y*G x y=tangentPairDet G x y by unfold tangentPairDet; ring,
      div_self hd,show G x x*G x y-G x y*G x x=0 by ring,zero_div,one_smul,zero_smul,sub_self,sub_zero]
  · unfold projectedNormal
    rw [show G y y*G x y-G x y*G y y=0 by ring,zero_div,zero_smul,sub_zero,
      show G x x*G y y-G x y*G x y=tangentPairDet G x y by unfold tangentPairDet; ring,
      div_self hd,one_smul,sub_self]

theorem hingeProjection_exact_normal_coordinates (P : PhysicalNormalPlane)
    (G : LinearMap.BilinForm ℝ Coord) (hG : ∀ x y,G x y=G y x) (x y z : Coord)
    (hd : tangentPairDet G x y≠0) (hM : (physicalHingeFrame P x y).det≠0) :
    projectedNormal G x y z=(projectedHingeCoordinates P x y z).time • projectedNormal G x y P.n+
      (projectedHingeCoordinates P x y z).axis • projectedNormal G x y P.m := by
  let M := physicalHingeFrame P x y
  let c := (physicalHingeFrameInv M).mulVec z
  have E : M.mulVec c=z := by
    change M.mulVec (M⁻¹.mulVec z)=z
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),Matrix.one_mulVec]
  have V := (physicalHingeFrame_coordinates P x y c).symm.trans E
  let L := physicalHingeProjection G x y
  have Hx : L x=0 := (physicalHingeProjection_apply G x y x).trans (projectedNormal_tangents G hG x y hd).1
  have Hy : L y=0 := (physicalHingeProjection_apply G x y y).trans (projectedNormal_tangents G hG x y hd).2
  calc
    _ = L z := (physicalHingeProjection_apply G x y z).symm
    _ = L (c 0 • x+c 1 • y+c 2 • P.n+c 3 • P.m) := congrArg L V.symm
    _ = c 2 • L P.n+c 3 • L P.m := by simp only [map_add,map_smul,Hx,Hy,smul_zero,add_zero,zero_add]
    _ = _ := by rw [show L P.n=projectedNormal G x y P.n from physicalHingeProjection_apply G x y P.n,
      show L P.m=projectedNormal G x y P.m from physicalHingeProjection_apply G x y P.m]; rfl

#print axioms physicalHingeFrame_original_det_ne_zero
#print axioms projectedHingeCoordinates_original
#print axioms hingeProjection_exact_normal_coordinates
end
end SAQG.Sections.Gravity.ReggeInterpolation
