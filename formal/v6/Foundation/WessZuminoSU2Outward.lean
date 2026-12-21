import Foundation.WessZuminoSU2HopfChart

/-! This ties the explicitly computed outward frame determinant to
the actual derivatives of the real-coordinate Hopf chart. No
orientation of a formal homology generator is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

noncomputable def hopfRealParam (x : Space3) : Fin 4 → ℝ :=
  ![Real.cos (x 0)*Real.cos (x 1),Real.cos (x 0)*Real.sin (x 1),
    Real.sin (x 0)*Real.cos (x 2),Real.sin (x 0)*Real.sin (x 2)]

theorem hopfRealParam_is_block (x : Space3) :
    hopfRealParam x =
      ![(hopfSU2.field x 0 0).re,(hopfSU2.field x 0 0).im,
        (hopfSU2.field x 0 1).re,(hopfSU2.field x 0 1).im] := by
  rw [hopfSU2_phase_form]
  funext i
  fin_cases i <;>
    simp [hopfRealParam,embeddedSU2Block,circleMap_zero_re,circleMap_zero_im]

theorem hopfRealParam_lies_unit_sphere (x : Space3) :
    (∑ i, (hopfRealParam x i)^2) = 1 := by
  calc
    _ = Real.cos (x 0)^2*(Real.sin (x 1)^2+Real.cos (x 1)^2) +
        Real.sin (x 0)^2*(Real.sin (x 2)^2+Real.cos (x 2)^2) := by
      norm_num [hopfRealParam,Fin.sum_univ_four,-Real.sin_sq_add_cos_sq]
      ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq,Real.sin_sq_add_cos_sq,mul_one,mul_one,add_comm,
          Real.sin_sq_add_cos_sq]

theorem hopfRealParam_contDiff : ContDiff ℝ 1 hopfRealParam := by
  apply contDiff_pi.2
  intro i
  have hCos (i : Fin 3) : ContDiff ℝ 1 (fun x : Space3 => Real.cos (x i)) :=
    Real.contDiff_cos.comp (hopfCoord i).contDiff
  have hSin (i : Fin 3) : ContDiff ℝ 1 (fun x : Space3 => Real.sin (x i)) :=
    Real.contDiff_sin.comp (hopfCoord i).contDiff
  fin_cases i
  · exact (hCos 0).mul (hCos 1)
  · exact (hCos 0).mul (hSin 1)
  · exact (hSin 0).mul (hCos 2)
  · exact (hSin 0).mul (hSin 2)

theorem hopfRealParam_dcoordinate (x a : Space3) (i : Fin 4) :
    (fderiv ℝ hopfRealParam x a) i = fderiv ℝ (fun y => hopfRealParam y i) x a := by
  let L : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h := (L.hasFDerivAt.comp x (hopfRealParam_contDiff.differentiable (by decide) x).hasFDerivAt).fderiv
  change L (fderiv ℝ hopfRealParam x a) = _
  rw [show (fun y => hopfRealParam y i) = L ∘ hopfRealParam by rfl, h]
  rfl

theorem hopfSphereFrame_outward_column (x : Space3) (i : Fin 4) :
    hopfSphereFrame (x 0) (x 1) (x 2) i 0 = hopfRealParam x i := by
  fin_cases i <;> rfl

theorem hopfSphereFrame_derivative_column (x : Space3) (i : Fin 4) (j : Fin 3) :
    hopfSphereFrame (x 0) (x 1) (x 2) i j.succ =
      (fderiv ℝ hopfRealParam x (spaceBasis j)) i := by
  rw [hopfRealParam_dcoordinate]
  have hCos (n : Fin 3) : HasFDerivAt (fun y : Space3 => Real.cos (y n))
      ((-Real.sin (x n)) • hopfCoord n) x := by
    change HasFDerivAt (Real.cos ∘ ⇑(hopfCoord n)) ((-Real.sin ((hopfCoord n) x)) • hopfCoord n) x
    exact (Real.hasDerivAt_cos ((hopfCoord n) x)).comp_hasFDerivAt x (hopfCoord n).hasFDerivAt
  have hSin (n : Fin 3) : HasFDerivAt (fun y : Space3 => Real.sin (y n))
      (Real.cos (x n) • hopfCoord n) x := by
    change HasFDerivAt (Real.sin ∘ ⇑(hopfCoord n)) (Real.cos ((hopfCoord n) x) • hopfCoord n) x
    exact (Real.hasDerivAt_sin ((hopfCoord n) x)).comp_hasFDerivAt x (hopfCoord n).hasFDerivAt
  fin_cases i
  · change _ = fderiv ℝ (fun y : Space3 => Real.cos (y 0)*Real.cos (y 1)) x (spaceBasis j)
    have hm : HasFDerivAt (fun y : Space3 => Real.cos (y 0) * Real.cos (y 1)) _ x :=
      (hCos 0).mul (hCos 1)
    rw [hm.fderiv]
    fin_cases j <;> simp [hopfSphereFrame,hopfCoord,spaceBasis] <;> ring
  · change _ = fderiv ℝ (fun y : Space3 => Real.cos (y 0)*Real.sin (y 1)) x (spaceBasis j)
    have hm : HasFDerivAt (fun y : Space3 => Real.cos (y 0) * Real.sin (y 1)) _ x :=
      (hCos 0).mul (hSin 1)
    rw [hm.fderiv]
    fin_cases j <;> simp [hopfSphereFrame,hopfCoord,spaceBasis] <;> ring
  · change _ = fderiv ℝ (fun y : Space3 => Real.sin (y 0)*Real.cos (y 2)) x (spaceBasis j)
    have hm : HasFDerivAt (fun y : Space3 => Real.sin (y 0) * Real.cos (y 2)) _ x :=
      (hSin 0).mul (hCos 2)
    rw [hm.fderiv]
    fin_cases j <;> simp [hopfSphereFrame,hopfCoord,spaceBasis] <;> ring
  · change _ = fderiv ℝ (fun y : Space3 => Real.sin (y 0)*Real.sin (y 2)) x (spaceBasis j)
    have hm : HasFDerivAt (fun y : Space3 => Real.sin (y 0) * Real.sin (y 2)) _ x :=
      (hSin 0).mul (hSin 2)
    rw [hm.fderiv]
    fin_cases j <;> simp [hopfSphereFrame,hopfCoord,spaceBasis] <;> ring

end SAQG.Foundation.WessZumino
