import Gravity.ReggeWedgeFrameDeterminant
import Gravity.ReggePhysicalCellVolumeBound
import Gravity.ReggeUniformPhysicalWedge

/-! Quantitative negative cell Gram determinant on the actual normalized
four vertex spokes, invariant through a true vertex permutation, and
its transfer to the physical conormal wedge of those spokes. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000

theorem AffineCell.raw_shape_jacobian_lower_at_hinge (S : AffineCell) (a C : ℝ)
    (ha : 0<a) (hC : 0≤C)
    (shape : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C) (scale : a≤C*S.h) :
    a^4≤96*C^8*S.jacobian := by
  let W := S.frame.toLinearEquiv.toLinearMap
  let V := S.frame.symm.toLinearEquiv.toLinearMap
  have hW : W.comp V=LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact S.frame.apply_symm_apply x
  have he : |W.det| * |V.det|=1 := by
    rw [←abs_mul,←LinearMap.det_comp,hW,LinearMap.det_id,abs_one]
  have hd : 1≤96*C^4 * |W.det| := by
    calc
      1=|W.det| * |V.det| := he.symm
      _≤|W.det| * (96*C^4) := mul_le_mul_of_nonneg_left (S.inverse_shape_abs_det_bound C hC shape) (abs_nonneg _)
      _=_ := mul_comm _ _
  have hs := pow_le_pow_left₀ ha.le scale 4
  rw [S.jacobian_eq_abs_det_normalized]
  change _≤96*C^8 * (S.h^4 * |W.det|)
  calc
    _≤(C*S.h)^4 := hs
    _=(C*S.h)^4*1 := (mul_one _).symm
    _≤(C*S.h)^4*(96*C^4 * |W.det|) := mul_le_mul_of_nonneg_left hd (by positivity)
    _=_ := by ring

def AffineCell.normalizedRebasedSpokes (S : AffineCell) (σ : Equiv.Perm Vtx) (a : ℝ) :
    Fin 4→Coord :=
  fun i => a⁻¹ • (S.rebaseCell σ).physicalLinear (refAxis i)

theorem AffineCell.normalizedRebasedSpokes_lorentz_det (S : AffineCell)
    (σ : Equiv.Perm Vtx) (a : ℝ) (ha : a≠0) :
    -(wedgeGramInFrame backgroundGram (S.normalizedRebasedSpokes σ a)).det =
      (1/1000:ℝ)*(S.jacobian/a^4)^2 := by
  have he : wedgeCoordinateFrame (S.normalizedRebasedSpokes σ a)=a⁻¹ • (S.rebaseCell σ).columns := by
    ext i j
    change a⁻¹*(S.rebaseCell σ).physicalLinear (refAxis j) i=a⁻¹*(S.rebaseCell σ).columns i j
    rw [(S.rebaseCell σ).columns_apply]
  rw [wedgeGramInFrame_det,he,Matrix.det_smul,Fintype.card_fin,backgroundGram_det,
    ←S.rebase_jacobian σ,(S.rebaseCell σ).columns_jacobian,div_pow,sq_abs]
  field_simp [ha]

theorem AffineCell.normalizedRebasedSpokes_lorentz_margin (S : AffineCell)
    (σ : Equiv.Perm Vtx) (a C : ℝ) (ha : 0<a) (hC : 0≤C)
    (shape : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C) (scale : a≤C*S.h) :
    1≤(1000*(96*C^8)^2)*(-(wedgeGramInFrame backgroundGram (S.normalizedRebasedSpokes σ a)).det) := by
  have h := S.raw_shape_jacobian_lower_at_hinge a C ha hC shape scale
  have hp : (0:ℝ)<a^4 := pow_pos ha _
  have hb : 1≤(96*C^8)*(S.jacobian/a^4) := by
    rw [←mul_div_assoc,le_div_iff₀ hp,one_mul]
    exact h
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hb 2
  rw [S.normalizedRebasedSpokes_lorentz_det σ a ha.ne']
  simpa only [one_pow] using hh.trans_eq (by ring)

theorem wedgeGramInFrame_background_entry (w : Fin 4→Coord) (i j : Fin 4) :
    wedgeGramInFrame backgroundGram w i j=flatPair (w i) (w j) := by
  let A := wedgeCoordinateFrame w
  have hA (k : Fin 4) : A.mulVecLin (Pi.single k 1) = w k := by
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
    rfl
  have h :
      (flatPair.comp A.mulVecLin A.mulVecLin).toMatrix'=wedgeGramInFrame backgroundGram w := by
    rw [LinearMap.BilinForm.toMatrix'_comp,Matrix.toMatrix'_mulVecLin]
    rfl
  rw [←h,LinearMap.BilinForm.toMatrix'_apply]
  change flatPair (A.mulVecLin (Pi.single i 1)) (A.mulVecLin (Pi.single j 1))=_
  rw [hA,hA]

/-- The actual normal representatives use the two missing vertex spokes
with their signed conormal coefficients, plus true hinge tangents. -/
theorem actual_conormal_lorentz_margin_from_normalized_cell (S : AffineCell)
    (σ : Equiv.Perm Vtx) (a C r s x₀ x₁ y₀ y₁ mR mS : ℝ) (y : Fin 4→Coord)
    (ha : 0<a) (hC : 0≤C) (_hR : 0≤mR) (hS : 0≤mS)
    (shape : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C) (scale : a≤C*S.h)
    (hr : mR≤r^2) (hs : mS≤s^2)
    (h₀ : y 0=S.normalizedRebasedSpokes σ a 0)
    (h₁ : y 1=S.normalizedRebasedSpokes σ a 1)
    (h₂ : y 2=r • S.normalizedRebasedSpokes σ a 2+x₀ • S.normalizedRebasedSpokes σ a 0+
      x₁ • S.normalizedRebasedSpokes σ a 1)
    (h₃ : y 3=s • S.normalizedRebasedSpokes σ a 3+y₀ • S.normalizedRebasedSpokes σ a 0+
      y₁ • S.normalizedRebasedSpokes σ a 1) :
    mR*mS≤(1000*(96*C^8)^2)*(-(wedgeGramInFrame backgroundGram y).det) := by
  let x := S.normalizedRebasedSpokes σ a
  let B := 1000*(96*C^8)^2
  have hG : 1≤B*(-(wedgeGramInFrame backgroundGram x).det) :=
    S.normalizedRebasedSpokes_lorentz_margin σ a C ha hC shape scale
  have hh : mR*mS≤r^2*s^2 := mul_le_mul hr hs hS (sq_nonneg _)
  rw [wedgeGramInFrame_det_spoke_change backgroundGram x y r s x₀ x₁ y₀ y₁ h₀ h₁ h₂ h₃]
  calc
    _≤(r*s)^2 := hh.trans_eq (by ring)
    _=(r*s)^2*1 := (mul_one _).symm
    _≤(r*s)^2*(B*(-(wedgeGramInFrame backgroundGram x).det)) := mul_le_mul_of_nonneg_left hG (sq_nonneg _)
    _=_ := by dsimp only [B]; ring

theorem flat_normalized_physical_wedge_Gram_eq_frame (P : PhysicalNormalPlane)
    (S : AffineCell) (a : ℝ) (ha : a≠0) (hS : 0<S.h) (u v : NVec ℝ) :
    Matrix.of (normalizedPhysicalGram S a (normalizedWedgeFrame P a u v)
      ((a^2)⁻¹ • S.flatSquaredEdge)) =
      wedgeGramInFrame backgroundGram (normalizedWedgeFrame P a u v) := by
  ext i j
  rw [Matrix.of_apply,normalizedPhysicalGram_apply,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ha),
    one_smul,metricFromSquaredEdges_flat S hS,wedgeGramInFrame_background_entry]

#print axioms AffineCell.raw_shape_jacobian_lower_at_hinge
#print axioms AffineCell.normalizedRebasedSpokes_lorentz_margin
#print axioms actual_conormal_lorentz_margin_from_normalized_cell
#print axioms flat_normalized_physical_wedge_Gram_eq_frame
end
end SAQG.Sections.Gravity.ReggeInterpolation
