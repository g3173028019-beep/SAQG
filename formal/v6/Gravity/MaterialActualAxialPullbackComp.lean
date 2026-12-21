import Gravity.MaterialActualAxialRetreat

/-! Coordinate functoriality in the actual registered four-dimensional
chart, including the source's inverse-coordinate input and the
non-identity axial-coordinate output. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def actualMaterialJacobianArray (f : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ) (q : H) :
    MaterialSmallMatrix := Matrix.of fun a i=>actualMaterialCoordinateJacobian f d e q a i

/-- This merely says that the coordinate map differentiates along the
registered four-dimensional chart; in ambient offset coordinates one
must not count an extraneous direction as a chart component. -/
def RespectsMaterialCoordinatePlane (f : H→H) (d : Fin 4→H)
    (e : Fin 4→H→L[ℝ]ℝ) (q : H) : Prop :=
  ∀ i,fderiv ℝ f q (d i)=∑ a,actualMaterialCoordinateJacobian f d e q a i • d a

private theorem actual_tensor_pullback_matrix (f : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    (g : H→MaterialSmallMatrix) (q : H) :
    actualMaterialTensorPullback f d e g q =
      (actualMaterialJacobianArray f d e q)ᵀ * (g (f q) * actualMaterialJacobianArray f d e q) := by
  ext i j
  simp only [actualMaterialTensorPullback,actualMaterialJacobianArray,Matrix.of_apply,
    Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem original_actual_material_coordinate_chain (f g : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    (q : H) (hf : DifferentiableAt ℝ f (g q)) (hg : DifferentiableAt ℝ g q)
    (plane : RespectsMaterialCoordinatePlane g d e q) :
    actualMaterialJacobianArray (f ∘ g) d e q =
      actualMaterialJacobianArray f d e (g q) * actualMaterialJacobianArray g d e q := by
  ext a i
  simp only [actualMaterialJacobianArray,Matrix.of_apply,Matrix.mul_apply]
  unfold actualMaterialCoordinateJacobian
  rw [(hf.hasFDerivAt.comp q hg.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  conv_lhs => rw [plane i]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [actualMaterialCoordinateJacobian,map_smul,smul_eq_mul]
  ring

theorem original_actual_material_pullback_comp (f g : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    (v : H→MaterialSmallMatrix) (q : H)
    (hf : DifferentiableAt ℝ f (g q)) (hg : DifferentiableAt ℝ g q)
    (plane : RespectsMaterialCoordinatePlane g d e q) :
    actualMaterialTensorPullback (f ∘ g) d e v q =
      actualMaterialTensorPullback g d e (actualMaterialTensorPullback f d e v) q := by
  rw [actual_tensor_pullback_matrix,original_actual_material_coordinate_chain f g d e q hf hg plane,
    actual_tensor_pullback_matrix,actual_tensor_pullback_matrix,Matrix.transpose_mul]
  simp only [Function.comp_apply,Matrix.mul_assoc]

/-- Actual inverse pullbacks on a collar are inverse on tensors, by
differentiating the local coordinate inverse identity. -/
theorem original_actual_material_inverse_pullbacks (ψ Φ : H→H) (d : Fin 4→H)
    (e : Fin 4→H→L[ℝ]ℝ) (h : H→MaterialSmallMatrix) (q : H)
    (hd : ∀ a i,e a (d i)= if a=i then 1 else 0)
    (hψ : DifferentiableAt ℝ ψ q) (hΦ : DifferentiableAt ℝ Φ (ψ q))
    (plane : RespectsMaterialCoordinatePlane ψ d e q)
    (inverse : Φ ∘ ψ =ᶠ[𝓝 q] id) :
    actualMaterialTensorPullback ψ d e (actualMaterialTensorPullback Φ d e h) q=h q := by
  rw [←original_actual_material_pullback_comp Φ ψ d e h q hΦ hψ plane,
    actual_tensor_pullback_matrix,inverse.eq_of_nhds]
  have E : actualMaterialJacobianArray (Φ ∘ ψ) d e q=1 := by
    ext a i
    simp only [actualMaterialJacobianArray,Matrix.of_apply,actualMaterialCoordinateJacobian,
      inverse.fderiv_eq,fderiv_id,ContinuousLinearMap.id_apply,hd,Matrix.one_apply]
  rw [E,Matrix.transpose_one,one_mul,mul_one]
  rfl

theorem original_actual_material_retreat_pullback_along_axial_map
    (G : ℝ×H→MaterialSmallMatrix) (r : H→MaterialSmallMatrix)
    (ψ : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ) (ξ : H→Fin 4→ℝ)
    (q : H) (i j : Fin 4)
    (hd : ∀ a b,e a (d b)= if a=b then 1 else 0)
    (hψ : DifferentiableAt ℝ ψ q) (plane : RespectsMaterialCoordinatePlane ψ d e q)
    (hξ : ∀ k,DifferentiableAt ℝ (fun x=>ξ x k) (ψ q))
    (hG : ∀ a b,DifferentiableAt ℝ (fun p=>G p a b) (0,ψ q))
    (hM : ∀ a b,HasDerivAt (fun t=>G (t,ψ q) a b) (r (ψ q) a b) 0) :
    HasDerivAt (fun t=>actualMaterialTensorPullback (materialAxialRetreat d ξ t ∘ ψ) d e
      (fun x=>G (t,x)) q i j)
      (actualMaterialTensorPullback ψ d e
        (fun x=>Matrix.of fun a b=>r x a b-materialNativeLie (fun y=>G (0,y)) d ξ x a b) q i j) 0 := by
  have V : DifferentiableAt ℝ (materialAxialVelocity d ξ) (ψ q) :=
    DifferentiableAt.fun_sum (fun a _=>(hξ a).smul (differentiableAt_const (d a)))
  have hT (t : ℝ) : DifferentiableAt ℝ (materialAxialRetreat d ξ t) (ψ q) :=
    differentiableAt_id.sub (V.const_smul t)
  have E (t : ℝ) := original_actual_material_pullback_comp (materialAxialRetreat d ξ t) ψ d e
    (fun x=>G (t,x)) q (hT t) hψ plane
  simp_rw [E]
  have D (a b : Fin 4) := original_material_retreat_pullback_derivative G r d e ξ (ψ q)
    a b hd hξ hG hM
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun a _=>
    HasDerivAt.fun_sum (u:=Finset.univ) (fun b _=>
      (D a b).const_mul ((actualMaterialCoordinateJacobian ψ d e q a i)*
        (actualMaterialCoordinateJacobian ψ d e q b j))))

/-- Exactly the source's opposite coordinate velocity, not an axial
variation taken only at ψ=id. -/
theorem original_actual_material_axial_coordinate_velocity (ψ : H→H) (d : Fin 4→H)
    (ξ : H→Fin 4→ℝ) (q : H) :
    HasDerivAt (fun t=>(materialAxialRetreat d ξ t ∘ ψ) q)
      (-materialAxialVelocity d ξ (ψ q)) 0 :=
  original_material_axial_retreat_velocity d ξ (ψ q)

#print axioms original_actual_material_coordinate_chain
#print axioms original_actual_material_pullback_comp
#print axioms original_actual_material_inverse_pullbacks
#print axioms original_actual_material_retreat_pullback_along_axial_map
#print axioms original_actual_material_axial_coordinate_velocity
end SAQG.Sections.Gravity.MaterialGramConnection
