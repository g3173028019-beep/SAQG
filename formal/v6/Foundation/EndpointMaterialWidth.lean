import Foundation.EndpointGeometry
import Foundation.EndpointSqueezedWidth

/-! Main.tex 699–734: holonomic area advance versus physical stretching,
and orthonormal conversion of the actual material-frame symplectic scale. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
namespace SAQG.Foundation.EndpointGeometry

section
variable {K : Type} [CommRing K]

/-- Here ihHalf represents iℏ/2, on the same registered common core. -/
def stretchGenerator (ihHalf : K) (f : AreaCoeff K) (k : Int) (n m : Nat) : K :=
  areaD ihHalf f k n m+2*shapeDHalf ihHalf f k n m

theorem stretchGenerator_center_first (ihHalf : K) (f : AreaCoeff K)
    (k : Int) (n m : Nat) :
    areaComm (stretchGenerator ihHalf) (areaShift (-1) x₁) f k n m =
      -ihHalf*areaShift (-1) x₁ f k n m := by
  unfold areaComm stretchGenerator areaD areaShift shapeDHalf dilation
  cases n with
  | zero => simp [x₁,eulerPlusOne,ofN]
  | succ n => simp [x₁,eulerPlusOne,ofN]; grind

theorem stretchGenerator_center_second (ihHalf : K) (f : AreaCoeff K)
    (k : Int) (n m : Nat) :
    areaComm (stretchGenerator ihHalf) (areaShift (-1) x₂) f k n m =
      -ihHalf*areaShift (-1) x₂ f k n m := by
  unfold areaComm stretchGenerator areaD areaShift shapeDHalf dilation
  cases m with
  | zero => simp [x₂,eulerPlusOne,ofN]
  | succ m => simp [x₂,eulerPlusOne,ofN]; grind

/-- The relative coordinate has the area grade −1 even though its
center-variable action is a derivative; therefore the response is −3/2
rather than the covector's −1/2 rate per logarithmic area. -/
theorem stretchGenerator_relative_first (ihHalf : K) (f : AreaCoeff K)
    (k : Int) (n m : Nat) :
    areaComm (stretchGenerator ihHalf) (areaShift (-1) partial₂) f k n m =
      3*ihHalf*areaShift (-1) partial₂ f k n m := by
  unfold areaComm stretchGenerator areaD areaShift shapeDHalf dilation partial₂
  simp [eulerPlusOne,ofN]
  grind

theorem stretchGenerator_relative_second (ihHalf : K) (f : AreaCoeff K)
    (k : Int) (n m : Nat) :
    areaComm (stretchGenerator ihHalf) (areaShift (-1) partial₁) f k n m =
      3*ihHalf*areaShift (-1) partial₁ f k n m := by
  unfold areaComm stretchGenerator areaD areaShift shapeDHalf dilation partial₁
  simp [eulerPlusOne,ofN]
  grind

end

noncomputable section

def materialOrthonormalGram (e : M2 ℝ) : Sym2 ℝ :=
  ⟨e.a^2+e.c^2,e.a*e.b+e.c*e.d,e.b^2+e.d^2⟩

theorem materialOrthonormalGram_exact (e : M2 ℝ) :
    mmul (transpose e) e=
      ⟨(materialOrthonormalGram e).tt,(materialOrthonormalGram e).ts,
        (materialOrthonormalGram e).ts,(materialOrthonormalGram e).ss⟩ := by
  unfold mmul transpose materialOrthonormalGram
  congr 1 <;> ring

theorem materialOrthonormalGram_det (e : M2 ℝ) :
    (materialOrthonormalGram e).det=(det e)^2 := by
  simp only [materialOrthonormalGram,Sym2.det,det]
  ring

theorem actual_material_bracket_proper (e : M2 ℝ) (he : 0<det e)
    (θ : ℝ) (a b : PlaneVector ℝ) :
    θ*areaPair (applyM e a) (applyM e b)=
      (θ*Real.sqrt (materialOrthonormalGram e).det)*areaPair a b := by
  rw [orientation_follows_determinant,materialOrthonormalGram_det,Real.sqrt_sq he.le]
  ring

def actualFixedPatchArea (coordinateArea : ℝ) (e : M2 ℝ) : ℝ :=
  coordinateArea*Real.sqrt (materialOrthonormalGram e).det

def actualMaterialTheta (coordinateArea scale : ℝ) (e : M2 ℝ) : ℝ :=
  scale/actualFixedPatchArea coordinateArea e

theorem actual_proper_material_scale_constant (coordinateArea scale : ℝ)
    (hA : 0<coordinateArea) (e : M2 ℝ) (he : 0<det e) :
    actualMaterialTheta coordinateArea scale e*Real.sqrt (materialOrthonormalGram e).det =
      scale/coordinateArea := by
  unfold actualMaterialTheta actualFixedPatchArea
  rw [materialOrthonormalGram_det,Real.sqrt_sq he.le]
  field_simp [he.ne',hA.ne']

theorem actual_proper_material_connector_log (coordinateArea scale : ℝ) (hA : 0<coordinateArea)
    (e : ℝ→M2 ℝ) (he : ∀ t,0<det (e t)) (t : ℝ) :
    HasDerivAt (fun t=>Real.log (actualMaterialTheta coordinateArea scale (e t)*
      Real.sqrt (materialOrthonormalGram (e t)).det)) 0 t := by
  have E : (fun t=>Real.log (actualMaterialTheta coordinateArea scale (e t)*
      Real.sqrt (materialOrthonormalGram (e t)).det)) =
    fun _ : ℝ=>Real.log (scale/coordinateArea) := by
    funext t
    rw [actual_proper_material_scale_constant coordinateArea scale hA _ (he t)]
  rw [E]
  exact hasDerivAt_const t _

theorem actual_isotropic_coordinate_vs_proper_variance (α s η : ℝ)
    (hα : 0<α) (hs : 0<s) (axis : Bool) :
    let e : M2 ℝ := ⟨s,0,0,s⟩
    let θ := actualMaterialTheta 1 α e
    let hθ : 0<θ := by
      have D : det e=s^2 := by simp [e,det,pow_two]
      unfold θ actualMaterialTheta actualFixedPatchArea
      rw [materialOrthonormalGram_det,D,Real.sqrt_sq (sq_nonneg s),one_mul]
      exact div_pos hα (sq_pos_of_pos hs)
    let V := EndpointSqueezedWidth.actualPreparedRelativeVector θ hθ
      (EndpointSqueezedWidth.squeezeCentreWidth_pos hθ η) axis
    ‖V‖^2=α*Real.exp (-2*η)/s^2 ∧ s^2*‖V‖^2=α*Real.exp (-2*η) := by
  dsimp only
  rw [EndpointSqueezedWidth.original_prepared_squeeze_relative_width]
  have E : actualMaterialTheta 1 α ⟨s,0,0,s⟩=α/s^2 := by
    have D : det (⟨s,0,0,s⟩:M2 ℝ)=s^2 := by simp [det,pow_two]
    rw [actualMaterialTheta,actualFixedPatchArea,materialOrthonormalGram_det,D,
      Real.sqrt_sq (sq_nonneg s),one_mul]
  rw [E]
  field_simp [hs.ne']
  trivial

#print axioms stretchGenerator_center_first
#print axioms stretchGenerator_relative_first
#print axioms actual_material_bracket_proper
#print axioms actual_proper_material_connector_log
#print axioms actual_isotropic_coordinate_vs_proper_variance
end
end SAQG.Foundation.EndpointGeometry
