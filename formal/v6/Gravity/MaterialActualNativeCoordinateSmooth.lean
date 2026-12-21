import Gravity.MaterialActualAxialPullbackComp
import Gravity.MaterialActualTameSmoothCoefficients

/-! Smoothness on the actual regular tube, not a presumed smooth
solution map: literal dual-frame Jacobian, computed metric decoder,
and exact P/Q axial cofactor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Set Filter
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark

theorem original_actual_material_pullback_smooth_at
    (Φ : MovingInput→MovingInput) (d : Fin 4→MovingInput) (e : Fin 4→MovingInput→L[ℝ]ℝ)
    (h : MovingInput→MaterialSmallMatrix) (q : MovingInput)
    (sΦ : ContDiffAt ℝ ∞ Φ q) (sh : MaterialSmoothRows h (Φ q)) :
    MaterialSmoothRows (actualMaterialTensorPullback Φ d e h) q := by
  have J (a i : Fin 4) : ContDiffAt ℝ ∞ (fun x=>actualMaterialCoordinateJacobian Φ d e x a i) q :=
    (e a).contDiff.contDiffAt.comp q ((sΦ.fderiv_right (by simp)).clm_apply contDiffAt_const)
  intro i j
  unfold actualMaterialTensorPullback
  simp only [Matrix.of_apply]
  exact ContDiffAt.sum (s:=Finset.univ) (fun a _=>ContDiffAt.sum (s:=Finset.univ) (fun b _=>
    ((J a i).mul (J b j)).mul ((sh a b).comp q sΦ)))

theorem original_actual_material_pullback_preserves_symmetry
    (Φ : MovingInput→MovingInput) (d : Fin 4→MovingInput) (e : Fin 4→MovingInput→L[ℝ]ℝ)
    (h : MovingInput→MaterialSmallMatrix) (q : MovingInput)
    (sh : ∀ i j,h (Φ q) i j=h (Φ q) j i) (i j : Fin 4) :
    actualMaterialTensorPullback Φ d e h q i j=actualMaterialTensorPullback Φ d e h q j i := by
  unfold actualMaterialTensorPullback
  simp only [Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg₂ (·*·)
    (mul_comm (actualMaterialCoordinateJacobian Φ d e q b i) (actualMaterialCoordinateJacobian Φ d e q a j))
    (sh b a)

#print axioms original_actual_material_pullback_smooth_at
#print axioms original_actual_material_pullback_preserves_symmetry
end SAQG.Sections.Gravity.MaterialGramConnection
