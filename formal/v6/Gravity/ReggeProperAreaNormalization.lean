import Gravity.ReggeHingeQuadrature
import Gravity.ReggeHingeAreaShift

/-! The actual flat proper-area measure in the weak limit is exactly
the intrinsic triangle area of the same three signed squared lengths.
The factor 1/2 is obtained by integrating over the actual reference
solid, not by a supplied measure normalization. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set MeasureTheory AffineStar SimplexStokes RegisteredHingeArea
open scoped BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 950000

theorem reference_triangle_real_volume_one_half :
    (volume : Measure (Ref 2)).real (solid 2)=(1:ℝ)/2 := by
  let f : Ref 2→L[ℝ] ℝ := ContinuousLinearMap.proj (0:Fin 2)
  have hFirst := reference_simplex_flux (n:=1) (0:Fin 2) f f.contDiff
  have hA : axisD 0 f=(fun _ : Ref 2 => (1:ℝ)) := by
    funext x
    unfold axisD
    rw [f.fderiv]
    simp [f,refAxis]
  have hB (y : Ref 1) :
      f ((0:Fin 2).insertNth (height y) y)-f ((0:Fin 2).insertNth 0 y)=1-y 0 := by
    simp [f,height,Fin.sum_univ_one]
  simp only [hA,hB,setIntegral_const,smul_eq_mul,mul_one] at hFirst
  let g : Ref 1→L[ℝ] ℝ := ContinuousLinearMap.proj (0:Fin 1)
  let w : Ref 1→ℝ := fun y => g y-(1/2)*(g y)^2
  have hw : ContDiff ℝ 1 w := g.contDiff.sub (contDiff_const.mul (g.contDiff.pow 2))
  have hSecond := reference_simplex_flux (n:=0) (0:Fin 1) w hw
  have hC (y : Ref 1) : axisD 0 w y=1-y 0 := by
    unfold axisD
    have hg : HasFDerivAt g g y := g.hasFDerivAt
    have hd := hg.sub ((hg.pow 2).const_mul (1/2:ℝ))
    change HasFDerivAt w (g-(1/2:ℝ) • ((2 • (g y)^1) • g)) y at hd
    rw [hd.fderiv]
    change g (refAxis (0:Fin 1))-(1/2:ℝ)*((2 • (g y)^1)*g (refAxis 0))=1-y 0
    simp [g,refAxis,two_nsmul] <;> ring
  have hD (y : Ref 0) :
      w ((0:Fin 1).insertNth (height y) y)-w ((0:Fin 1).insertNth 0 y)=(1:ℝ)/2 := by
    norm_num [w,g,height]
  have hS0 : solid 0=(univ : Set (Ref 0)) := by
    ext x
    simp [solid]
  have hV0 : (volume : Measure (Ref 0)).real (solid 0)=1 := by
    rw [hS0,Measure.real,volume_pi,Measure.pi_empty_univ,ENNReal.toReal_one]
  simp only [hC,hD,setIntegral_const,smul_eq_mul,hV0,one_mul] at hSecond
  exact hFirst.trans hSecond

def ProperParam.squaredSides (P : ProperParam 2) : Fin 3→ℝ :=
  ![flatPair (P.vertex (some 0)-P.vertex none) (P.vertex (some 0)-P.vertex none),
    flatPair (P.vertex (some 1)-P.vertex none) (P.vertex (some 1)-P.vertex none),
    flatPair (P.vertex (some 1)-P.vertex (some 0)) (P.vertex (some 1)-P.vertex (some 0))]

private theorem properTriangle_vertex_spoke (P : ProperParam 2) (i : Fin 2) :
    P.vertex (some i)-P.vertex none=P.tangent (refAxis i) := by
  unfold ProperParam.vertex ProperParam.embed
  simp only [simplexRefVertex,map_zero,add_zero]
  abel

theorem ProperParam.squaredSides_gram (P : ProperParam 2) :
    gramDet P.squaredSides=P.gram.det := by
  let x := P.tangent (refAxis (0:Fin 2))
  let y := P.tangent (refAxis (1:Fin 2))
  have h₁ : P.vertex (some 1)-P.vertex (some 0)=y-x := by
    dsimp only [x,y]
    rw [←properTriangle_vertex_spoke P 0,←properTriangle_vertex_spoke P 1]
    abel
  change gramDet ![flatPair (P.vertex (some 0)-P.vertex none) (P.vertex (some 0)-P.vertex none),
    flatPair (P.vertex (some 1)-P.vertex none) (P.vertex (some 1)-P.vertex none),
    flatPair (P.vertex (some 1)-P.vertex (some 0)) (P.vertex (some 1)-P.vertex (some 0))]=_
  rw [properTriangle_vertex_spoke P 0,properTriangle_vertex_spoke P 1,h₁]
  change gramDet ![lorentz x x,lorentz y y,lorentz (y-x) (y-x)]=_
  rw [gram_of_vectors,Matrix.det_fin_two]
  simp only [P.gram_apply]
  simp only [←flatPair_apply]
  rw [flatPair_comm y x]
  change flatPair x x*flatPair y y-(flatPair x y)^2=
    flatPair x x*flatPair y y-flatPair x y*flatPair x y
  ring

theorem ProperParam.properArea_eq_intrinsic (P : ProperParam 2) :
    P.properArea=triangleArea P.squaredSides := by
  rw [ProperParam.properArea,reference_triangle_real_volume_one_half,
    triangleArea,P.squaredSides_gram,ProperParam.density]
  ring

end
end SAQG.Sections.Gravity.ReggeInterpolation
