import Causal.ActualWardEndpoints

/-! The true endpoint matrices are the Schur complement of the actual
length Hessian evaluated on the explicit five-coordinate lifting maps.
The two `QuadraticGluing` gradients read those matrices directly. -/
namespace SAQG.Causal.FacetTransport
open Matrix ContinuousLinearMap
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 370000

abbrev WardHessian := NorthLengthVariation→L[ℝ]NorthLengthVariation→L[ℝ]ℝ

def wardSchurPair (H : WardHessian) (r s : NorthLengthVariation) : ℝ :=
  H r s-H r northPoleImpulse*H northPoleImpulse s/H northPoleImpulse northPoleImpulse

theorem ward_schur_pair_symm (H : WardHessian) (S : ∀ r s, H r s=H s r)
    (r s : NorthLengthVariation) : wardSchurPair H r s=wardSchurPair H s r := by
  unfold wardSchurPair
  rw [S r s,S r northPoleImpulse,S northPoleImpulse s]
  ring

def wardSchurFirst (H : WardHessian) (s : NorthLengthVariation) : NorthLengthVariation→ₗ[ℝ]ℝ where
  toFun r := wardSchurPair H r s
  map_add' := by
    intro r t
    unfold wardSchurPair
    simp only [map_add,add_apply,div_eq_mul_inv]
    ring
  map_smul' := by
    intro c r
    unfold wardSchurPair
    simp only [map_smul,smul_apply,smul_eq_mul,RingHom.id_apply,div_eq_mul_inv]
    ring

theorem ward_schur_lift_of_stationary (H : WardHessian) (r s : NorthLengthVariation) (f : ℝ)
    (N : H northPoleImpulse northPoleImpulse≠0)
    (P : H (r+f•northPoleImpulse) northPoleImpulse=0) :
    wardSchurPair H r s=H (r+f•northPoleImpulse) s := by
  have Q : f=-(H r northPoleImpulse)/H northPoleImpulse northPoleImpulse := by
    apply (eq_div_iff N).2
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul] at P
    linarith
  unfold wardSchurPair
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,Q,div_eq_mul_inv]
  ring

private theorem ward_coordinates_expand (x : CutCoordinates) :
    (∑ i : Fin 5, x i•coordinateImpulse i)=x := by
  ext i
  simp [coordinateImpulse,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

private theorem ward_schur_sum_readback (H : WardHessian) (L : CutCoordinates→ₗ[ℝ]NorthLengthVariation)
    (x : CutCoordinates) (s : NorthLengthVariation) :
    (∑ i : Fin 5, x i*wardSchurPair H (L (coordinateImpulse i)) s)=wardSchurPair H (L x) s := by
  let T := (wardSchurFirst H s).comp L
  have E := congrArg (fun t => T t) (ward_coordinates_expand x)
  simp only [map_sum,map_smul,smul_eq_mul] at E
  exact E

def wardMeasuredEndpointQuadratic (H : WardHessian) (x y : ℝ)
    (S : ∀ r s, H r s=H s r) : EndpointQuadratic where
  incoming i j := wardSchurPair H (wardEnd false x (coordinateImpulse i)) (wardEnd false x (coordinateImpulse j))
  outgoing i j := wardSchurPair H (wardEnd true y (coordinateImpulse i)) (wardEnd true y (coordinateImpulse j))
  mixed i j := wardSchurPair H (wardEnd false x (coordinateImpulse i)) (wardEnd true y (coordinateImpulse j))
  incoming_sym := by ext i j; exact ward_schur_pair_symm H S _ _
  outgoing_sym := by ext i j; exact ward_schur_pair_symm H S _ _

theorem actual_ward_right_gradient_readback (H : WardHessian) (x y : ℝ)
    (S : ∀ r s, H r s=H s r) (a b : CutCoordinates) (i : Fin 5) :
    rightGradient (wardMeasuredEndpointQuadratic H x y S) a b i =
      wardSchurPair H (wardEnd false x a+wardEnd true y b) (wardEnd true y (coordinateImpulse i)) := by
  let I := wardEnd false x
  let O := wardEnd true y
  let q := O (coordinateImpulse i)
  change (∑ j : Fin 5, wardSchurPair H q (O (coordinateImpulse j))*b j)+
    (∑ j : Fin 5, wardSchurPair H (I (coordinateImpulse j)) q*a j) =
    wardSchurPair H (I a+O b) q
  have AE : (∑ j : Fin 5, wardSchurPair H q (O (coordinateImpulse j))*b j)=
      ∑ j : Fin 5, b j*wardSchurPair H (O (coordinateImpulse j)) q := by
    apply Finset.sum_congr rfl
    intro j _
    rw [ward_schur_pair_symm H S q (O (coordinateImpulse j)),mul_comm]
  have BE : (∑ j : Fin 5, wardSchurPair H (I (coordinateImpulse j)) q*a j)=
      ∑ j : Fin 5, a j*wardSchurPair H (I (coordinateImpulse j)) q := by
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [AE,BE,ward_schur_sum_readback,ward_schur_sum_readback]
  have H' := (wardSchurFirst H q).map_add (I a) (O b)
  exact (add_comm _ _).trans H'.symm

theorem actual_ward_left_gradient_readback (H : WardHessian) (x y : ℝ)
    (S : ∀ r s, H r s=H s r) (a b : CutCoordinates) (i : Fin 5) :
    leftGradient (wardMeasuredEndpointQuadratic H x y S) a b i =
      wardSchurPair H (wardEnd false x a+wardEnd true y b) (wardEnd false x (coordinateImpulse i)) := by
  let I := wardEnd false x
  let O := wardEnd true y
  let q := I (coordinateImpulse i)
  change (∑ j : Fin 5, wardSchurPair H q (I (coordinateImpulse j))*a j)+
    (∑ j : Fin 5, wardSchurPair H q (O (coordinateImpulse j))*b j) =
    wardSchurPair H (I a+O b) q
  have E (L : CutCoordinates→ₗ[ℝ]NorthLengthVariation) (z : CutCoordinates) :
      (∑ j : Fin 5, wardSchurPair H q (L (coordinateImpulse j))*z j)=
      ∑ j : Fin 5, z j*wardSchurPair H (L (coordinateImpulse j)) q := by
    apply Finset.sum_congr rfl
    intro j _
    rw [ward_schur_pair_symm H S q (L (coordinateImpulse j)),mul_comm]
  rw [E I a,E O b,ward_schur_sum_readback,ward_schur_sum_readback]
  exact ((wardSchurFirst H q).map_add (I a) (O b)).symm

#print axioms ward_schur_lift_of_stationary
#print axioms actual_ward_right_gradient_readback
#print axioms actual_ward_left_gradient_readback
end
end SAQG.Causal.FacetTransport
