import Gravity.Section27RectangularSpectrum
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! Constant-coordinate frames between the normalized rectangular
periodic coordinates and the actual complex flat chart at a branch. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Complex InnerProductSpace Laplacian
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 900000

def pillowComplexToPlane : ℂ →L[ℝ] Plane :=
  ContinuousLinearMap.pi ![Complex.reCLM,Complex.imCLM]

theorem pillow_complex_axis_one : pillowComplexToPlane 1 = Pi.single (0:Fin 2) (1:ℝ) := by
  funext i
  fin_cases i <;> simp [pillowComplexToPlane]

theorem pillow_complex_axis_I : pillowComplexToPlane I = Pi.single (1:Fin 2) (1:ℝ) := by
  funext i
  fin_cases i <;> simp [pillowComplexToPlane]

def pillowFrame (c : Plane) (d : ℝ) (z : ℂ) : Plane := c+d⁻¹ • pillowComplexToPlane z

theorem pillow_flat_affine_laplacian (U : Plane→ℝ) (H : ContDiff ℝ 2 U) (c : Plane) (d : ℝ) (z : ℂ) :
    Δ (U ∘ pillowFrame c d) z =
      (d^2)⁻¹*(iteratedFDeriv ℝ 2 U (pillowFrame c d z) (fun _=>Pi.single (0:Fin 2) 1))+
      (d^2)⁻¹*(iteratedFDeriv ℝ 2 U (pillowFrame c d z) (fun _=>Pi.single (1:Fin 2) 1)) := by
  let E := d⁻¹ • pillowComplexToPlane
  let V := fun x : Plane=>U (c+x)
  have VC : ContDiff ℝ 2 V := H.comp (contDiff_const.add contDiff_id)
  have D := E.iteratedFDeriv_comp_right VC z (i:=2) (by norm_num)
  change iteratedFDeriv ℝ 2 (U ∘ pillowFrame c d) z = _ at D
  rw [iteratedFDeriv_comp_add_left] at D
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [D]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let B := iteratedFDeriv ℝ 2 U (pillowFrame c d z)
  change B (fun i=>E (![1,1] i))+ B (fun i=>E (![I,I] i)) =
    (d^2)⁻¹ * B (fun _=>Pi.single (0:Fin 2) 1)+(d^2)⁻¹ * B (fun _=>Pi.single (1:Fin 2) 1)
  have W₀ : (fun i : Fin 2=>E (![1,1] i)) =
      fun i : Fin 2=>d⁻¹ • Pi.single (0:Fin 2) (1:ℝ) := by
    funext i
    fin_cases i <;>
      change d⁻¹ • pillowComplexToPlane 1=d⁻¹ • Pi.single (0:Fin 2) (1:ℝ) <;>
      rw [pillow_complex_axis_one]
  have W₁ : (fun i : Fin 2=>E (![I,I] i)) =
      fun i : Fin 2=>d⁻¹ • Pi.single (1:Fin 2) (1:ℝ) := by
    funext i
    fin_cases i <;>
      change d⁻¹ • pillowComplexToPlane I=d⁻¹ • Pi.single (1:Fin 2) (1:ℝ) <;>
      rw [pillow_complex_axis_I]
  rw [W₀,W₁,B.map_smul_univ,B.map_smul_univ]
  simp [smul_eq_mul,pow_two,mul_inv_rev]

#print axioms pillow_complex_axis_one
#print axioms pillow_complex_axis_I
#print axioms pillow_flat_affine_laplacian
end
end SAQG.Full.Gravity.ProductScreen
