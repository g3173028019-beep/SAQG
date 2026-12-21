import Gravity.Section11SolutionMeasure
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Actual finite-mode Weyl Gaussian expectation, including pair phases,
on the quotient picked out by the original right inverse and same current.
Inactive representatives create no second Gaussian state. -/
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
noncomputable section
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

def physicalOneWeylGaussian {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V) (v : V) : ℂ :=
  Complex.exp (((-(Ω v (J v))/4:ℝ):ℂ))

def physicalTwoWeylGaussian {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V) (v w : V) : ℂ :=
  Complex.exp (((-(Ω v w)/2:ℝ):ℂ)*Complex.I) *
    physicalOneWeylGaussian Ω J (v+w)

theorem original_same_gaussian_on_common_lifted_weyl_observables
    (B : X →ₗ[ℝ] Y) (L : Y → X) (right : ∀ y, B (L y)=y)
    (J : Y →ₗ[ℝ] Y) (Ω : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (v w : X) :
    let e := physicalLiftSolutionEquiv B L right
    let JX := e.symm.toLinearMap.comp (J.comp e.toLinearMap)
    let ΩX : (X ⧸ LinearMap.ker B) →ₗ[ℝ] (X ⧸ LinearMap.ker B) →ₗ[ℝ] ℝ :=
      (Ω.comp e.toLinearMap).compl₂ e.toLinearMap
    physicalTwoWeylGaussian ΩX JX (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) =
      physicalTwoWeylGaussian Ω J (B v) (B w) := by
  intro e JX ΩX
  have F (x : X) : e (Submodule.Quotient.mk x)=B x :=
    LinearMap.quotKerEquivOfSurjective_apply_mk B _ x
  have G (a b : X ⧸ LinearMap.ker B) : ΩX a b = Ω (e a) (e b) := rfl
  have GJ (a : X ⧸ LinearMap.ker B) : e (JX a) = J (e a) := by
    change e (e.symm (J (e a))) = _
    exact e.apply_symm_apply _
  simp only [physicalTwoWeylGaussian,physicalOneWeylGaussian,G,GJ]
  simp only [map_add,F]

theorem original_Gaussian_same_for_every_null_lift
    (B : X →ₗ[ℝ] Y) (J : Y →ₗ[ℝ] Y) (Ω : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (v w nv nw : X) (hv : B nv=0) (hw : B nw=0) :
    physicalTwoWeylGaussian Ω J (B (v+nv)) (B (w+nw)) =
      physicalTwoWeylGaussian Ω J (B v) (B w) := by
  rw [map_add,map_add,hv,hw,add_zero,add_zero]

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.original_same_gaussian_on_common_lifted_weyl_observables
#print axioms SAQG.Sections.Gravity.Section11.original_Gaussian_same_for_every_null_lift
