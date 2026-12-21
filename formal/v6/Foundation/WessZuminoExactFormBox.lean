import Foundation.WessZuminoAffineFace
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-! Ordinary Stokes for an arbitrary exact 3-form on the actual
three-coordinate box, using the same finite-dimensional divergence
theorem as the Cartan-specific calculation. The two-form and its
pullback are genuine Mathlib continuous alternating forms. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology Nat
namespace SAQG.Foundation.WessZumino

abbrev WZTwoFormOn (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  F → F [⋀^Fin 2]→L[ℝ] ℝ

abbrev WZTwoForm := WZTwoFormOn Space3

noncomputable def wzTwoFormFaceComponent (form : WZTwoForm) (i : Fin 3) (x : Space3) : ℝ :=
  ((-1 : ℝ)^i.val) • form x (i.removeNth spaceBasis)

noncomputable def wzExactFormBoundaryFlux (form : WZTwoForm) (a b : Space3) : ℝ :=
  ∑ i : Fin 3, ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      wzTwoFormFaceComponent form i (Fin.insertNth i (b i) x)) -
    ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      wzTwoFormFaceComponent form i (Fin.insertNth i (a i) x))

theorem wzTwoFormFaceComponent_contDiff (form : WZTwoForm) (hform : ContDiff ℝ 1 form) (i : Fin 3) :
    ContDiff ℝ 1 (wzTwoFormFaceComponent form i) :=
  ContDiff.const_smul ((-1:ℝ)^i.val)
    ((ContinuousAlternatingMap.apply ℝ Space3 ℝ (i.removeNth spaceBasis)).contDiff.comp hform)

theorem wzExactForm_density_is_divergence (form : WZTwoForm) (hform : ContDiff ℝ 1 form) (x : Space3) :
    extDeriv form x spaceBasis = ∑ i : Fin 3, fderiv ℝ (wzTwoFormFaceComponent form i) x (spaceBasis i) := by
  rw [extDeriv_apply (hform.differentiable (by decide) x)]
  apply Finset.sum_congr rfl
  intro i _
  have hC : ContDiff ℝ 1 (fun y => form y (i.removeNth spaceBasis)) :=
    (ContinuousAlternatingMap.apply ℝ Space3 ℝ (i.removeNth spaceBasis)).contDiff.comp hform
  have h := hC.differentiable (by decide) x
  let M : ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ ((-1:ℝ)^i.val)
  have hM : HasFDerivAt (wzTwoFormFaceComponent form i)
      (M.comp (fderiv ℝ (fun y => form y (i.removeNth spaceBasis)) x)) x :=
    M.hasFDerivAt.comp x h.hasFDerivAt
  rw [hM.fderiv]
  simp [M,ContinuousLinearMap.comp_apply,smul_eq_mul]

theorem wzExactForm_box_stokes (form : WZTwoForm) (hform : ContDiff ℝ 1 form)
    (a b : Space3) (hab : a ≤ b) :
    (∫ x in Icc a b, extDeriv form x spaceBasis) = wzExactFormBoundaryFlux form a b := by
  let f := wzTwoFormFaceComponent form
  have hC (i : Fin 3) : ContDiff ℝ 1 (f i) := wzTwoFormFaceComponent_contDiff form hform i
  have hi : IntegrableOn (fun x => ∑ i : Fin 3, fderiv ℝ (f i) x (spaceBasis i)) (Icc a b) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply Continuous.continuousOn
    apply continuous_finsetSum _ (fun i _ => ?_)
    exact (ContinuousLinearMap.apply ℝ ℝ (spaceBasis i)).continuous.comp
      ((hC i).continuous_fderiv (by decide))
  simp_rw [wzExactForm_density_is_divergence form hform]
  exact MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    a b hab f (fun i x => fderiv ℝ (f i) x) ∅ Set.countable_empty
    (fun i => (hC i).continuous.continuousOn)
    (fun x _ i => ((hC i).differentiable (by decide) x).hasFDerivAt) hi

/-- Every real top form sees exactly the oriented Jacobian of the genuine
three-coordinate tangent map. This supplies the same signed coefficient
for both the closed-chain Stokes and the local sheet integral. -/
theorem wzTopForm_on_linear_frame (η : Space3 [⋀^Fin 3]→L[ℝ] ℝ)
    (L : Space3 →L[ℝ] Space3) :
    η (fun i => L (spaceBasis i)) = L.det * η spaceBasis := by
  let b : Module.Basis (Fin 3) ℝ Space3 := Pi.basisFun ℝ (Fin 3)
  have hb : (b : Fin 3 → Space3) = spaceBasis := by
    funext i
    simp [b,spaceBasis,Pi.basisFun_apply]
  let η' := η.toAlternatingMap
  change η' ((L : Space3 →ₗ[ℝ] Space3) ∘ spaceBasis) = L.det * η' spaceBasis
  rw [← hb]
  conv_lhs => rw [η'.eq_smul_basis_det b]
  change η' b * b.det ((L : Space3 →ₗ[ℝ] Space3) ∘ b) = L.det * η' b
  rw [b.det_comp,b.det_self]
  change η' b * (L.det * 1) = L.det * η' b
  rw [mul_one,mul_comm]

theorem wzMultilinear_compMap_contDiff
    {𝕜 E₁ E₂ G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (n : WithTop ℕ∞) :
    ContDiff 𝕜 n (fun fg : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 => E₂) G ×
      (Fin 2 → E₁ →L[𝕜] E₂) => fg.1.compContinuousLinearMap fg.2) := by
  have h := (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    𝕜 (fun _ : Fin 2 => E₁) (fun _ : Fin 2 => E₂) G).contDiff (n := n)
  exact (h.comp contDiff_snd).clm_apply contDiff_fst

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def wzPullbackTwoForm (form : WZTwoFormOn F) (f : E → F) : WZTwoFormOn E :=
  fun x => (form (f x)).compContinuousLinearMap (fderiv ℝ f x)

theorem wzPullbackTwoForm_contDiff (form : WZTwoFormOn F) (hform : ContDiff ℝ 1 form)
    (f : E → F) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (wzPullbackTwoForm form f) := by
  let M (x : E) := ((form (f x)).toContinuousMultilinearMap).compContinuousLinearMap
    (fun _ => fderiv ℝ f x)
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by decide)
  have hDF : ContDiff ℝ 1 (fun x : E => fun _ : Fin 2 => fderiv ℝ f x) :=
    contDiff_pi.2 fun _ => hD
  let hS : (F [⋀^Fin 2]→L[ℝ] ℝ) →ₗᵢ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => F) ℝ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapLI
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by decide)
  have hInto : ContDiff ℝ 1 (fun x : E => (form (f x)).toContinuousMultilinearMap) := by
    change ContDiff ℝ 1 (hS ∘ (form ∘ f))
    exact hS.contDiff.comp (hform.comp hf₁)
  have hM : ContDiff ℝ 1 M :=
    (wzMultilinear_compMap_contDiff (𝕜 := ℝ) (E₁ := E) (E₂ := F) (G := ℝ) 1).comp (hInto.prodMk hDF)
  let B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ →L[ℝ]
    (E [⋀^Fin 2]→L[ℝ] ℝ) := (2:ℝ)⁻¹ • ContinuousMultilinearMap.alternatizationL
  have hB : ContDiff ℝ 1 (B ∘ M) := B.contDiff.comp hM
  convert hB using 1
  funext x
  let u := wzPullbackTwoForm form f x
  have hMu : M x = u.toContinuousMultilinearMap := by
    ext xs
    rfl
  change u = (2:ℝ)⁻¹ • ContinuousMultilinearMap.alternatization (M x)
  rw [hMu,ContinuousAlternatingMap.alternatization_toContinuousMultilinearMap]
  have hfact : (Fintype.card (Fin 2))! = 2 := by decide
  rw [hfact,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

theorem wzExtDeriv_pullback_basis (form : WZTwoFormOn F) (hform : ContDiff ℝ 1 form)
    (f : Space3 → F) (hf : ContDiff ℝ 2 f) (x : Space3) :
    extDeriv (wzPullbackTwoForm form f) x spaceBasis =
      extDeriv form (f x) (fun i => fderiv ℝ f x (spaceBasis i)) := by
  have he := extDeriv_pullback (ω := form) (f := f) (x := x)
    (hform.differentiable (by decide) (f x)) hf.contDiffAt (by simp)
  exact congrArg (fun α => α spaceBasis) he

theorem wzExactForm_box_pullback_stokes (form : WZTwoFormOn F) (hform : ContDiff ℝ 1 form)
    (f : Space3 → F) (hf : ContDiff ℝ 2 f)
    (a b : Space3) (hab : a ≤ b) :
    (∫ x in Icc a b, extDeriv form (f x) (fun i => fderiv ℝ f x (spaceBasis i))) =
      wzExactFormBoundaryFlux (wzPullbackTwoForm form f) a b := by
  simp_rw [← wzExtDeriv_pullback_basis form hform f hf]
  exact wzExactForm_box_stokes _ (wzPullbackTwoForm_contDiff form hform f hf) a b hab

end SAQG.Foundation.WessZumino
