import Foundation.WessZuminoDuffyFaces
import Mathlib.LinearAlgebra.Determinant

/-! The Duffy chart really parametrizes the interior of the real
affine 3-simplex with positive Jacobian. These are the precise
coordinates needed to compare the cubical Stokes integral to the
ordinary oriented simplex integral. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

def wzDuffyCartesian (x : Real3) : Real3 :=
  ![x 0,(1-x 0)*x 1,(1-x 0)*(1-x 1)*x 2]

def wzOpenCube3 : Set Real3 := {x | ∀ i, x i ∈ Ioo (0:ℝ) 1}
def wzOpenSimplex3 : Set Real3 :=
  {y | (∀ i, 0 < y i) ∧ y 0+y 1+y 2 < 1}

noncomputable def wzDuffyCartesianInverse (y : Real3) : Real3 :=
  ![y 0,y 1/(1-y 0),y 2/(1-y 0-y 1)]

theorem wzDuffyCartesian_reweights (x : Real3) :
    su3Barycentric3 (wzDuffyCartesian x) = wzDuffy3 x := by
  funext i
  fin_cases i <;> simp [su3Barycentric3,wzDuffyCartesian,wzDuffy3]; ring

theorem wzDuffyCartesian_maps_open (x : Real3) (hx : x ∈ wzOpenCube3) :
    wzDuffyCartesian x ∈ wzOpenSimplex3 := by
  have h (i : Fin 3) : 0 < x i ∧ 0 < 1-x i := ⟨(hx i).1,sub_pos.mpr (hx i).2⟩
  constructor
  · intro i
    fin_cases i
    · exact (h 0).1
    · exact mul_pos (h 0).2 (h 1).1
    · exact mul_pos (mul_pos (h 0).2 (h 1).2) (h 2).1
  · have ht := mul_pos (mul_pos (h 0).2 (h 1).2) (h 2).2
    change x 0+(1-x 0)*x 1+(1-x 0)*(1-x 1)*x 2 < 1
    nlinarith

theorem wzDuffyCartesianInverse_maps_open (y : Real3) (hy : y ∈ wzOpenSimplex3) :
    wzDuffyCartesianInverse y ∈ wzOpenCube3 := by
  have h0 : 0 < 1-y 0 := by linarith [hy.2,hy.1 1,hy.1 2]
  have h1 : 0 < 1-y 0-y 1 := by linarith [hy.2,hy.1 2]
  intro i
  fin_cases i
  · change 0 < y 0 ∧ y 0 < 1
    exact ⟨hy.1 0,by linarith⟩
  · change 0 < y 1/(1-y 0) ∧ y 1/(1-y 0) < 1
    exact ⟨div_pos (hy.1 1) h0,(div_lt_iff₀ h0).2 (by linarith [hy.2,hy.1 2])⟩
  · change 0 < y 2/(1-y 0-y 1) ∧ y 2/(1-y 0-y 1) < 1
    exact ⟨div_pos (hy.1 2) h1,(div_lt_iff₀ h1).2 (by linarith [hy.2])⟩

theorem wzDuffyCartesianInverse_duffy (x : Real3) (hx : x ∈ wzOpenCube3) :
    wzDuffyCartesianInverse (wzDuffyCartesian x) = x := by
  have h0 : 1-x 0 ≠ 0 := (sub_pos.mpr (hx 0).2).ne'
  have h1 : 1-x 1 ≠ 0 := (sub_pos.mpr (hx 1).2).ne'
  funext i
  fin_cases i
  · rfl
  · change ((1-x 0)*x 1)/(1-x 0) = x 1
    rw [mul_comm, mul_div_cancel_right₀ _ h0]
  · change ((1-x 0)*(1-x 1)*x 2)/(1-x 0-(1-x 0)*x 1) = x 2
    rw [show 1-x 0-(1-x 0)*x 1 = (1-x 0)*(1-x 1) by ring,
      mul_comm, mul_div_cancel_right₀ _ (mul_ne_zero h0 h1)]

theorem wzDuffyCartesian_inverse (y : Real3) (hy : y ∈ wzOpenSimplex3) :
    wzDuffyCartesian (wzDuffyCartesianInverse y) = y := by
  have h0 : 0 < 1-y 0 := by linarith [hy.2,hy.1 1,hy.1 2]
  have h1 : 0 < 1-y 0-y 1 := by linarith [hy.2,hy.1 2]
  funext i
  fin_cases i
  · rfl
  · change (1-y 0)*(y 1/(1-y 0)) = y 1
    field_simp
  · change (1-y 0)*(1-y 1/(1-y 0))*(y 2/(1-y 0-y 1)) = y 2
    rw [show (1-y 0)*(1-y 1/(1-y 0)) = 1-y 0-y 1 by field_simp]
    field_simp

theorem wzDuffyCartesian_open_image : wzDuffyCartesian '' wzOpenCube3 = wzOpenSimplex3 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact wzDuffyCartesian_maps_open x hx
  · intro y hy
    exact ⟨wzDuffyCartesianInverse y,wzDuffyCartesianInverse_maps_open y hy,
      wzDuffyCartesian_inverse y hy⟩

theorem wzDuffyCartesian_open_injective : InjOn wzDuffyCartesian wzOpenCube3 := by
  intro x hx y hy h
  rw [← wzDuffyCartesianInverse_duffy x hx,← wzDuffyCartesianInverse_duffy y hy,h]

noncomputable def wzDuffyJacobianCLM (p : Real3) : Real3 →L[ℝ] Real3 :=
  let E (i : Fin 3) : Real3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  ContinuousLinearMap.pi ![
    E 0,(-p 1) • E 0 + (1-p 0) • E 1,
    (-(1-p 1)*p 2) • E 0 + (-(1-p 0)*p 2) • E 1 + ((1-p 0)*(1-p 1)) • E 2]

theorem wzDuffyCartesian_hasFDerivAt (p : Real3) :
    HasFDerivAt wzDuffyCartesian (wzDuffyJacobianCLM p) p := by
  let E (i : Fin 3) : Real3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h (i : Fin 3) : HasFDerivAt (fun x : Real3 => x i) (E i) p := (E i).hasFDerivAt
  have h1 (i : Fin 3) : HasFDerivAt (fun x : Real3 => 1-x i) (-E i) p :=
    (h i).const_sub 1
  apply hasFDerivAt_pi.2
  intro i
  fin_cases i
  · exact h 0
  · have hd := (h1 0).mul (h 1)
    convert hd using 1
    · funext x
      rfl
    · apply ContinuousLinearMap.ext
      intro x
      change (-p 1)*x 0+(1-p 0)*x 1 = (1-p 0)*x 1+p 1*(-x 0)
      ring
  · have hd := ((h1 0).mul (h1 1)).mul (h 2)
    convert hd using 1
    · funext x
      rfl
    · apply ContinuousLinearMap.ext
      intro x
      change (-(1-p 1)*p 2)*x 0 + (-(1-p 0)*p 2)*x 1 + ((1-p 0)*(1-p 1))*x 2 =
        ((1-p 0)*(1-p 1))*x 2 + p 2*((1-p 0)*(-x 1)+(1-p 1)*(-x 0))
      ring

theorem wzDuffyJacobian_det (p : Real3) :
    (wzDuffyJacobianCLM p).det = (1-p 0)^2*(1-p 1) := by
  change (wzDuffyJacobianCLM p).toLinearMap.det = _
  rw [← LinearMap.det_toMatrix']
  have he : LinearMap.toMatrix' (wzDuffyJacobianCLM p).toLinearMap =
      !![1,0,0;-p 1,1-p 0,0;-(1-p 1)*p 2,-(1-p 0)*p 2,(1-p 0)*(1-p 1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix'_apply,wzDuffyJacobianCLM,ContinuousLinearMap.pi_apply,Pi.single_apply]
  rw [he,Matrix.det_fin_three]
  simp
  ring

theorem wzDuffyJacobian_pos (p : Real3) (hp : p ∈ wzOpenCube3) :
    0 < (wzDuffyJacobianCLM p).det := by
  rw [wzDuffyJacobian_det]
  exact mul_pos (sq_pos_of_pos (sub_pos.mpr (hp 0).2)) (sub_pos.mpr (hp 1).2)

end SAQG.Foundation.WessZumino
