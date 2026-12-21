import Gravity.MaterialActualTameCoordinatePullback
import Gravity.MaterialActualAxialMetricLie

/-! The time derivative of the real coordinate pullback by the source's
negative axial motion. The Jacobian is differentiated as a spatial
Fréchet derivative of the moving coordinate map, not supplied as a jet. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def materialAxialVelocity (d : Fin 4→H) (ξ : H→Fin 4→ℝ) (x : H) : H :=
  ∑ a,ξ x a • d a

def materialAxialRetreat (d : Fin 4→H) (ξ : H→Fin 4→ℝ) (t : ℝ) (x : H) : H :=
  x-t • materialAxialVelocity d ξ x

def materialNativeLie (g : H→MaterialSmallMatrix) (d : Fin 4→H)
    (ξ : H→Fin 4→ℝ) (q : H) (i j : Fin 4) : ℝ :=
  (∑ k, ξ q k * fderiv ℝ (fun x=>g x i j) q (d k)) +
  (∑ k, fderiv ℝ (fun x=>ξ x k) q (d i) * g q k j) +
  (∑ k, fderiv ℝ (fun x=>ξ x k) q (d j) * g q i k)

private theorem material_axial_velocity_deriv (d : Fin 4→H) {ξ : H→Fin 4→ℝ}
    {q : H} (hf : ∀ k,DifferentiableAt ℝ (fun x=>ξ x k) q) :
    HasFDerivAt (materialAxialVelocity d ξ)
      (∑ k,(fderiv ℝ (fun x=>ξ x k) q).smulRight (d k)) q := by
  exact HasFDerivAt.fun_sum (fun k _=>(hf k).hasFDerivAt.smul_const (d k))

theorem original_material_axial_retreat_velocity (d : Fin 4→H) (ξ : H→Fin 4→ℝ) (q : H) :
    HasDerivAt (fun t=>materialAxialRetreat d ξ t q) (-materialAxialVelocity d ξ q) 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const (materialAxialVelocity d ξ q)).const_sub q
  simpa only [materialAxialRetreat,one_smul,id_eq] using h

private theorem material_axial_retreat_spatial (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    {ξ : H→Fin 4→ℝ} {q : H} (hf : ∀ k,DifferentiableAt ℝ (fun x=>ξ x k) q)
    (hd : ∀ a i,e a (d i)= if a=i then 1 else 0) (t : ℝ) (a i : Fin 4) :
    actualMaterialCoordinateJacobian (materialAxialRetreat d ξ t) d e q a i =
      (if a=i then 1 else 0) - t*fderiv ℝ (fun x=>ξ x a) q (d i) := by
  have h := (hasFDerivAt_id q).sub ((material_axial_velocity_deriv d hf).const_smul t)
  unfold actualMaterialCoordinateJacobian
  rw [show fderiv ℝ (materialAxialRetreat d ξ t) q=_ from h.fderiv]
  have eq : ((ContinuousLinearMap.id ℝ H : H →L[ℝ] H) -
      t • ∑ k,(fderiv ℝ (fun x=>ξ x k) q).smulRight (d k)) (d i)
      = d i - t • ∑ k,fderiv ℝ (fun x=>ξ x k) q (d i) • d k := by
    simp [sum_apply]
  change e a (((ContinuousLinearMap.id ℝ H : H→L[ℝ]H) -
      t • ∑ k,(fderiv ℝ (fun x=>ξ x k) q).smulRight (d k)) (d i))=_
  rw [show _ = d i - t • ∑ k,fderiv ℝ (fun x=>ξ x k) q (d i) • d k from eq]
  simp [map_sum,hd,mul_ite]

private theorem material_joint_at_retreat (G : ℝ×H→MaterialSmallMatrix)
    (d : Fin 4→H) (ξ : H→Fin 4→ℝ) (q : H) (a b : Fin 4) (m : ℝ)
    (hG : DifferentiableAt ℝ (fun p=>G p a b) (0,q))
    (hM : HasDerivAt (fun t=>G (t,q) a b) m 0) :
    HasDerivAt (fun t=>G (t,materialAxialRetreat d ξ t q) a b)
      (m-∑ k,ξ q k*fderiv ℝ (fun x=>G (0,x) a b) q (d k)) 0 := by
  let L := fderiv ℝ (fun p=>G p a b) (0,q)
  have w := (hasDerivAt_id (0:ℝ)).prodMk (original_material_axial_retreat_velocity d ξ q)
  have B := hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 w (by simp [materialAxialRetreat])
  have E := hG.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) q)) rfl
  have T : L (1,0)=m := E.unique hM
  let I : H→L[ℝ] ℝ×H := (0 : H→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ H)
  have P : HasFDerivAt (fun x=>G (0,x) a b) (L.comp I) q :=
    hG.hasFDerivAt.comp q I.hasFDerivAt
  have X (u : H) : L (0,u)=fderiv ℝ (fun x=>G (0,x) a b) q u :=
    (congrArg (fun v : H→L[ℝ]ℝ=>v u) P.fderiv).symm
  have total : L (1,-materialAxialVelocity d ξ q)=
      m-∑ k,ξ q k*fderiv ℝ (fun x=>G (0,x) a b) q (d k) := by
    rw [show ((1:ℝ),-materialAxialVelocity d ξ q)=(1,0)-(0,materialAxialVelocity d ξ q) by simp,
      map_sub,T,X]
    congr 1
    simp [materialAxialVelocity,map_sum,map_smul,smul_eq_mul]
  rw [←total]
  exact B

/-- Both spatial Jacobian terms and the shifted evaluation term are
computed by actual Fréchet differentiation. -/
theorem original_material_retreat_pullback_derivative (G : ℝ×H→MaterialSmallMatrix)
    (r : H→MaterialSmallMatrix) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    (ξ : H→Fin 4→ℝ) (q : H) (i j : Fin 4)
    (hd : ∀ a b,e a (d b)= if a=b then 1 else 0)
    (hξ : ∀ k,DifferentiableAt ℝ (fun x=>ξ x k) q)
    (hG : ∀ a b,DifferentiableAt ℝ (fun p=>G p a b) (0,q))
    (hM : ∀ a b,HasDerivAt (fun t=>G (t,q) a b) (r q a b) 0) :
    HasDerivAt (fun t=>actualMaterialTensorPullback (materialAxialRetreat d ξ t) d e
      (fun x=>G (t,x)) q i j)
      (r q i j-materialNativeLie (fun x=>G (0,x)) d ξ q i j) 0 := by
  let δ := fun a b : Fin 4=>if a=b then (1:ℝ) else 0
  let B := fun a b : Fin 4=>fderiv ℝ (fun x=>ξ x a) q (d b)
  let A := fun a b : Fin 4=>∑ k,ξ q k*fderiv ℝ (fun x=>G (0,x) a b) q (d k)
  have J (a b : Fin 4) : HasDerivAt
      (fun t=>actualMaterialCoordinateJacobian (materialAxialRetreat d ξ t) d e q a b) (-B a b) 0 := by
    have H := ((hasDerivAt_id (0:ℝ)).mul_const (B a b)).const_sub (δ a b)
    simpa only [material_axial_retreat_spatial d e hξ hd,B,δ,one_mul,id_eq] using H
  have J0 (a b : Fin 4) :
      actualMaterialCoordinateJacobian (materialAxialRetreat d ξ 0) d e q a b=δ a b := by
    rw [material_axial_retreat_spatial d e hξ hd,zero_mul,sub_zero]
  have H := HasDerivAt.fun_sum (u:=Finset.univ) (fun a _=>
    HasDerivAt.fun_sum (u:=Finset.univ) (fun b _=>
      ((J a i).fun_mul (J b j)).fun_mul
        (material_joint_at_retreat G d ξ q a b (r q a b) (hG a b) (hM a b))))
  have H' : HasDerivAt (fun t=>actualMaterialTensorPullback (materialAxialRetreat d ξ t) d e
      (fun x=>G (t,x)) q i j)
      (∑ a,∑ b, (((-B a i)*δ b j+δ a i*(-B b j))*G (0,q) a b+
        (δ a i*δ b j)*(r q a b-A a b))) 0 := by
    simpa only [J0,materialAxialRetreat,zero_smul,sub_zero,
      actualMaterialTensorPullback,Matrix.of_apply] using H
  convert H' using 1
  change r q i j-(A i j+(∑ a,B a i*G (0,q) a j)+(∑ b,B b j*G (0,q) i b))=_
  have E : (∑ a : Fin 4,∑ b : Fin 4,
      (((-B a i)*δ b j+δ a i*(-B b j))*G (0,q) a b+
        (δ a i*δ b j)*(r q a b-A a b))) =
      (-∑ a,B a i*G (0,q) a j)+(-∑ b,B b j*G (0,q) i b)+(r q i j-A i j) := by
    have Hsplit (a b : Fin 4) :
        (((-B a i)*δ b j+δ a i*(-B b j))*G (0,q) a b+
          (δ a i*δ b j)*(r q a b-A a b)) =
        δ b j*(-(B a i*G (0,q) a b))+
        δ a i*(-(B b j*G (0,q) a b))+
        δ b j*(δ a i*(r q a b-A a b)) := by ring
    simp_rw [Hsplit,Finset.sum_add_distrib]
    simp only [δ,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_neg_distrib]
    have term : (∑ a : Fin 4, ∑ b : Fin 4, if a=i then -(B b j*G (0,q) a b) else 0)
        = -∑ b : Fin 4,B b j*G (0,q) i b := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_neg_distrib]
    rw [term]
  rw [E]
  ring

#print axioms original_material_axial_retreat_velocity
#print axioms original_material_retreat_pullback_derivative
end SAQG.Sections.Gravity.MaterialGramConnection
