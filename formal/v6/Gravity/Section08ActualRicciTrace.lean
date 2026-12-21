import Gravity.Section08ActualRiemannChart
import Gravity.Section08NormalDensityGuard
import Mathlib.LinearAlgebra.Trace

/-! Actual Ricci is the trace of the geometric Riemann endomorphism.
Its coordinate scalar contraction and positive volume density have a
literal Jacobian factor, not an orientation sign choice. -/
open Matrix
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar GeodesicBVP GeodesicEdge
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1950000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem rieAdd {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (u v : A→L[ℝ]B) (a : A) :
    (u+v) a=u a+v a := rfl

private theorem rieSmul {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (r : ℝ) (u : A→L[ℝ]B) (a : A) :
    (r • u) a=r • u a := rfl

def actualRiemannTraceEndo (Γ : X→Connection X) (x b c : X) : X→ₗ[ℝ]X where
  toFun a := coordinateRiemann Γ x a b c
  map_add' a a' := by
    simp only [coordinateRiemann,map_add,rieAdd]
    abel
  map_smul' r a := by
    simp only [coordinateRiemann,map_smul,rieSmul,RingHom.id_apply]
    module

def actualTraceRicci (Γ : X→Connection X) (x : X) : X→ₗ[ℝ]X→ₗ[ℝ]ℝ :=
  LinearMap.mk₂ ℝ (fun b c=>LinearMap.trace ℝ X (actualRiemannTraceEndo Γ x b c))
    (by
      intro b b' c
      rw [←map_add]
      congr 1
      ext a
      change coordinateRiemann Γ x a (b+b') c=
        coordinateRiemann Γ x a b c+coordinateRiemann Γ x a b' c
      simp only [coordinateRiemann,map_add,rieAdd]
      abel)
    (by
      intro r b c
      rw [←map_smul]
      congr 1
      ext a
      change coordinateRiemann Γ x a (r • b) c=r • coordinateRiemann Γ x a b c
      simp only [coordinateRiemann,map_smul,rieSmul]
      module)
    (by
      intro b c c'
      rw [←map_add]
      congr 1
      ext a
      change coordinateRiemann Γ x a b (c+c')=
        coordinateRiemann Γ x a b c+coordinateRiemann Γ x a b c'
      simp only [coordinateRiemann,map_add,rieAdd]
      abel)
    (by
      intro r b c
      rw [←map_smul]
      congr 1
      ext a
      change coordinateRiemann Γ x a b (r • c)=r • coordinateRiemann Γ x a b c
      simp only [coordinateRiemann,map_smul,rieSmul]
      module)

theorem actual_Ricci_trace_chart_covariance
    (Γ : X→Connection X) (Γ' : Y→Connection Y) (x : X) (y : Y)
    (J : X≃ₗ[ℝ]Y)
    (law : ∀ a b c,J (coordinateRiemann Γ x a b c)=coordinateRiemann Γ' y (J a) (J b) (J c))
    (b c : X) :
    actualTraceRicci Γ x b c=actualTraceRicci Γ' y (J b) (J c) := by
  have E : J.conj (actualRiemannTraceEndo Γ x b c)=actualRiemannTraceEndo Γ' y (J b) (J c) := by
    ext q
    obtain ⟨a,rfl⟩ := J.surjective q
    rw [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,LinearEquiv.coe_toLinearMap,J.symm_apply_apply]
    exact law a b c
  change LinearMap.trace ℝ X (actualRiemannTraceEndo Γ x b c)=
    LinearMap.trace ℝ Y (actualRiemannTraceEndo Γ' y (J b) (J c))
  rw [←E,LinearMap.trace_conj']

def coordinateBilinMatrix (B : Coord→ₗ[ℝ] Coord→ₗ[ℝ] ℝ) : Matrix4 :=
  fun i j=>B (axis i) (axis j)

def coordinateTransitionMatrix (J : Coord→ₗ[ℝ]Coord) : Matrix4 :=
  fun i j=>J (axis j) i

private theorem trace_axis_sum (v : Coord) : ∑ i,v i • axis i=v := by
  funext j
  simp [axis,Finset.sum_apply,Pi.smul_apply]

theorem coordinateBilinMatrix_chart
    (B B' : Coord→ₗ[ℝ]Coord→ₗ[ℝ]ℝ) (J : Coord→ₗ[ℝ]Coord)
    (law : ∀ a b,B a b=B' (J a) (J b)) :
    coordinateBilinMatrix B=(coordinateTransitionMatrix J)ᵀ*coordinateBilinMatrix B'*
      coordinateTransitionMatrix J := by
  ext i j
  change B (axis i) (axis j)=_
  rw [law]
  conv_lhs => rw [←trace_axis_sum (J (axis i)),←trace_axis_sum (J (axis j))]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Matrix.mul_apply,Matrix.transpose_apply,coordinateTransitionMatrix,coordinateBilinMatrix,
    Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

theorem actual_Ricci_component_trace_chart
    (Γ Γ' : Coord→Connection Coord) (x y : Coord) (J : Coord≃ₗ[ℝ]Coord)
    (law : ∀ a b c,J (coordinateRiemann Γ x a b c)=coordinateRiemann Γ' y (J a) (J b) (J c)) :
    coordinateBilinMatrix (actualTraceRicci Γ x)=
      (coordinateTransitionMatrix J.toLinearMap)ᵀ*coordinateBilinMatrix (actualTraceRicci Γ' y)*
        coordinateTransitionMatrix J.toLinearMap :=
  coordinateBilinMatrix_chart _ _ _ (actual_Ricci_trace_chart_covariance Γ Γ' x y J law)

def coordinateInvariantScalar (G Ric : Matrix4) : ℝ :=
  Matrix.trace (G⁻¹*Ricᵀ)

theorem original_coordinate_scalar_contraction_invariant
    (G G' R R' M : Matrix4)
    (_hG : IsUnit G.det) (hG' : IsUnit G'.det) (hM : IsUnit M.det)
    (eG : G=Mᵀ*G'*M) (eR : R=Mᵀ*R'*M) :
    coordinateInvariantScalar G R=coordinateInvariantScalar G' R' := by
  have m₀ := Matrix.nonsing_inv_mul M hM
  have m₁ := Matrix.mul_nonsing_inv M hM
  have mT : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  have t₀ := Matrix.nonsing_inv_mul Mᵀ mT
  have t₁ := Matrix.mul_nonsing_inv Mᵀ mT
  have eqI : G⁻¹=M⁻¹*G'⁻¹*(Mᵀ)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [eG]
    simp only [mul_assoc]
    rw [←mul_assoc (Mᵀ)⁻¹ Mᵀ (G'*M),t₀,one_mul,
      ←mul_assoc G'⁻¹ G' M,Matrix.nonsing_inv_mul _ hG',one_mul,m₀]
  have RT : Rᵀ=Mᵀ*R'ᵀ*M := by
    rw [eR,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,mul_assoc]
  unfold coordinateInvariantScalar
  rw [eqI,RT]
  simp only [mul_assoc]
  rw [←mul_assoc (Mᵀ)⁻¹ Mᵀ (R'ᵀ*M),t₀,one_mul,
    Matrix.trace_mul_comm M⁻¹,←mul_assoc]
  rw [mul_assoc (G'⁻¹*R'ᵀ) M M⁻¹,m₁,mul_one]

theorem original_coordinate_volume_Jacobian
    (G G' M : Matrix4) (h : G=Mᵀ*G'*M) (_hG' : G'.det<0) :
    coordinateVolumeDensity G=abs M.det *coordinateVolumeDensity G' := by
  unfold coordinateVolumeDensity
  rw [h,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    show -(M.det*G'.det*M.det)=M.det^2*(-G'.det) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

#print axioms actual_Ricci_trace_chart_covariance
#print axioms actual_Ricci_component_trace_chart
#print axioms original_coordinate_scalar_contraction_invariant
#print axioms original_coordinate_volume_Jacobian
end
end SAQG.Sections.Gravity.ReggeInterpolation
