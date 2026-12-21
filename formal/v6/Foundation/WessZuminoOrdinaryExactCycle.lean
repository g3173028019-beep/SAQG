import Foundation.WessZuminoExactFormCycle
import Foundation.WessZuminoDuffyIntegral

/-! Closed integer affine simplices annihilate any actual exact
three-form. The positive Duffy determinant and the real Bochner
change of variables are verified, so the result uses the ordinary
oriented simplex integral, not a substitute integration rule. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
open Set Filter MeasureTheory Function
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

theorem wzDuffy_integral_changeVariables_real (f : Real3 → ℝ) :
    (∫ y in wzClosedSimplex3, f y) =
      ∫ x in Icc (0 : Real3) 1, ((1-x 0)^2*(1-x 1)) • f (wzDuffyCartesian x) := by
  calc
    _ = ∫ y in wzOpenSimplex3, f y := setIntegral_congr_set wzOpenSimplex3_ae_eq_closed.symm
    _ = ∫ y in wzDuffyCartesian '' wzOpenCube3, f y := by rw [wzDuffyCartesian_open_image]
    _ = ∫ x in wzOpenCube3, |(wzDuffyJacobianCLM x).det| • f (wzDuffyCartesian x) :=
      integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) wzOpenCube3_isOpen.measurableSet
        (fun x _ => (wzDuffyCartesian_hasFDerivAt x).hasFDerivWithinAt)
        wzDuffyCartesian_open_injective f
    _ = ∫ x in wzOpenCube3, ((1-x 0)^2*(1-x 1)) • f (wzDuffyCartesian x) := by
      apply setIntegral_congr_fun wzOpenCube3_isOpen.measurableSet
      intro x hx
      change |(wzDuffyJacobianCLM x).det| • f (wzDuffyCartesian x) =
        ((1-x 0)^2*(1-x 1)) • f (wzDuffyCartesian x)
      rw [abs_of_nonneg (wzDuffyJacobian_pos x hx).le,wzDuffyJacobian_det x]
    _ = _ := setIntegral_congr_set wzOpenCube3_ae_eq_closed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def wzOrdinaryExactField (f : Real4 → F) : Real3 → F := f ∘ su3Barycentric3

noncomputable def wzOrdinaryExactDensity (form : WZTwoFormOn F) (f : Real4 → F) (x : Real3) : ℝ :=
  extDeriv form (wzOrdinaryExactField f x)
    (fun j => fderiv ℝ (wzOrdinaryExactField f) x (spaceBasis j))

theorem wzDuffyExactDensity_eq_ordinary (form : WZTwoFormOn F)
    (f : Real4 → F) (hf : ContDiff ℝ 2 f) (x : Real3) :
    extDeriv form (f (wzDuffy3 x)) (fun j => fderiv ℝ (f ∘ wzDuffy3) x (spaceBasis j)) =
      ((1-x 0)^2*(1-x 1))*wzOrdinaryExactDensity form f (wzDuffyCartesian x) := by
  let g := wzOrdinaryExactField f
  have he : f ∘ wzDuffy3 = g ∘ wzDuffyCartesian := by
    funext p
    exact congrArg f (wzDuffyCartesian_reweights p).symm
  have hg : ContDiff ℝ 2 g := hf.comp wzBarycentric3_contDiff
  have h := ((hg.differentiable (by decide) (wzDuffyCartesian x)).hasFDerivAt.comp
    x (wzDuffyCartesian_hasFDerivAt x)).fderiv
  rw [he,h,← wzDuffyCartesian_reweights x]
  let η := (extDeriv form (g (wzDuffyCartesian x))).compContinuousLinearMap
    (fderiv ℝ g (wzDuffyCartesian x))
  change η (fun j => wzDuffyJacobianCLM x (spaceBasis j)) =
    ((1-x 0)^2*(1-x 1))*η spaceBasis
  rw [wzTopForm_on_linear_frame,wzDuffyJacobian_det]

theorem wzOrdinaryExactIntegral_eq_duffy (form : WZTwoFormOn F)
    (f : Real4 → F) (hf : ContDiff ℝ 2 f) :
    (∫ x in wzClosedSimplex3,wzOrdinaryExactDensity form f x) =
      ∫ x in Icc (0:Real3) 1, extDeriv form (f (wzDuffy3 x))
        (fun j => fderiv ℝ (f ∘ wzDuffy3) x (spaceBasis j)) := by
  rw [wzDuffy_integral_changeVariables_real]
  simp_rw [wzDuffyExactDensity_eq_ordinary form f hf,smul_eq_mul]

theorem wzOrdinaryExact_closed_chain {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (form : WZTwoFormOn F) (hform : ContDiff ℝ 1 form)
    (Fmap : ι → Real4 → F) (hF : ∀ i, ContDiff ℝ 2 (Fmap i))
    (f : ι × Fin 4 → κ) (V : κ → Duffy2 → F) (hV : ∀ k, Differentiable ℝ (V k))
    (c : ι → ℤ)
    (hTrace : ∀ i j, EqOn (wzGenericDuffyFace (Fmap i) j) (V (f (i,j))) (Icc (0:Duffy2) 1))
    (hCycle : ∀ k, (∑ a : ι × Fin 4, if f a = k then c a.1*wzSimplexFaceSign a.2 else 0) = 0) :
    (∑ i,(c i : ℝ)*∫ x in wzClosedSimplex3,wzOrdinaryExactDensity form (Fmap i) x) = 0 := by
  simp_rw [wzOrdinaryExactIntegral_eq_duffy form _ (hF _)]
  exact wzDuffyExactForm_closed_chain form hform Fmap hF f V hV c hTrace hCycle

end SAQG.Foundation.WessZumino
