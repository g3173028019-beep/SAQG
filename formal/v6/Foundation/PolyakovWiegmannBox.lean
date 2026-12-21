import Foundation.PolyakovWiegmann
import Foundation.WessZuminoBox

/-! Six-face, oriented-box version of the exact Polyakov--Wiegmann
product and conjugation formulas. Uses the same Bochner rectangular
Stokes theorem, directions, and orientation as the checked WZ
variation. No connection terms or global choice of extension are
implicit in this ungauged transgression. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

noncomputable def pwBoxDensity (U : SmoothSU3 Space3) : Space3 → ℂ :=
  cubeDensity U (spaceBasis 0) (spaceBasis 1) (spaceBasis 2)

noncomputable def pwBoxAction (U : SmoothSU3 Space3) (a b : Space3) : ℂ :=
  ∫ x in Icc a b, pwBoxDensity U x

noncomputable def pwFace (U V : SmoothSU3 Space3) (i : Fin 3) : Space3 → ℂ :=
  pwTwoForm U V (spaceBasis (i+1)) (spaceBasis (i+2))

noncomputable def pwBoundaryFlux (U V : SmoothSU3 Space3) (a b : Space3) : ℂ :=
  ∑ i : Fin 3, ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      pwFace U V i (Fin.insertNth i (b i) x)) -
    ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      pwFace U V i (Fin.insertNth i (a i) x))

noncomputable def pwBoxExterior (U V : SmoothSU3 Space3) : Space3 → ℂ :=
  pwExterior U V (spaceBasis 0) (spaceBasis 1) (spaceBasis 2)

theorem pwBoxExterior_divergence (U V : SmoothSU3 Space3) (x : Space3) :
    pwBoxExterior U V x = ∑ i : Fin 3, dC (pwFace U V i) x (spaceBasis i) := by
  rw [Fin.sum_univ_three]
  rfl

theorem pwFace_contDiff (U V : SmoothSU3 Space3) (i : Fin 3) :
    ContDiff ℝ 1 (pwFace U V i) := pwTwoForm_contDiff_one U V _ _

theorem pwExterior_integrableOn (U V : SmoothSU3 Space3) (a b : Space3) :
    IntegrableOn (pwBoxExterior U V) (Icc a b) := by
  have he : pwBoxExterior U V = fun x => ∑ i : Fin 3, dC (pwFace U V i) x (spaceBasis i) :=
    funext (pwBoxExterior_divergence U V)
  rw [he]
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply Continuous.continuousOn
  apply continuous_finsetSum _ (fun i _ => ?_)
  exact (ContinuousLinearMap.apply ℝ ℂ (spaceBasis i)).continuous.comp
    ((pwFace_contDiff U V i).continuous_fderiv (by decide))

theorem pwBoxStokes (U V : SmoothSU3 Space3) (a b : Space3) (hab : a ≤ b) :
    (∫ x in Icc a b, pwBoxExterior U V x) = pwBoundaryFlux U V a b := by
  have he : pwBoxExterior U V = fun x => ∑ i : Fin 3, dC (pwFace U V i) x (spaceBasis i) :=
    funext (pwBoxExterior_divergence U V)
  have hi := pwExterior_integrableOn U V a b
  rw [he] at hi ⊢
  exact MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    a b hab (pwFace U V) (fun i x => fderiv ℝ (pwFace U V i) x) ∅ Set.countable_empty
      (fun i => (pwFace_contDiff U V i).continuous.continuousOn)
      (fun x _ i => ((pwFace_contDiff U V i).differentiable (by decide) x).hasFDerivAt)
      hi

theorem pwBoxDensity_integrableOn (U : SmoothSU3 Space3) (a b : Space3) :
    IntegrableOn (pwBoxDensity U) (Icc a b) :=
  (cubeDensity_contDiff_one U _ _ _).continuous.continuousOn.integrableOn_compact isCompact_Icc

theorem polyakovWiegmann_box (U V : SmoothSU3 Space3) (a b : Space3) (hab : a ≤ b) :
    pwBoxAction (smoothProduct U V) a b =
      pwBoxAction U a b + pwBoxAction V a b - 3 * pwBoundaryFlux U V a b := by
  have hE := pwExterior_integrableOn U V a b
  unfold pwBoxAction
  have he : pwBoxDensity (smoothProduct U V) =
      fun x => pwBoxDensity U x + pwBoxDensity V x - 3 * pwBoxExterior U V x :=
    funext (polyakovWiegmann_pointwise U V _ _ _)
  rw [he]
  have hiUV : IntegrableOn (fun x => pwBoxDensity U x + pwBoxDensity V x) (Icc a b) :=
    (pwBoxDensity_integrableOn U a b).add (pwBoxDensity_integrableOn V a b)
  change (∫ x in Icc a b, pwBoxDensity U x + pwBoxDensity V x - 3*pwBoxExterior U V x) = _
  rw [integral_sub hiUV (hE.const_mul 3),
    integral_add (pwBoxDensity_integrableOn U a b) (pwBoxDensity_integrableOn V a b),
    integral_const_mul,pwBoxStokes U V a b hab]

theorem pwBoxAction_inv (U : SmoothSU3 Space3) (a b : Space3) :
    pwBoxAction (inverseGauge U) a b = -pwBoxAction U a b := by
  unfold pwBoxAction
  have he : pwBoxDensity (inverseGauge U) = fun x => -pwBoxDensity U x :=
    funext (cubeDensity_inverseGauge U _ _ _)
  rw [he,integral_neg]

theorem polyakovWiegmann_conjugation_box (G U : SmoothSU3 Space3) (a b : Space3) (hab : a ≤ b) :
    pwBoxAction (vectorGauge G U) a b =
      pwBoxAction U a b - 3 *
        (pwBoundaryFlux G U a b + pwBoundaryFlux (smoothProduct G U) (inverseGauge G) a b) := by
  rw [vectorGauge_as_products,polyakovWiegmann_box _ _ a b hab,polyakovWiegmann_box G U a b hab,
    pwBoxAction_inv]
  ring

noncomputable def parameterSlice (U : SmoothSU3 VariationChart) (r : ℝ) : SmoothSU3 Space3 where
  field x := U.field (r,x)
  smooth := U.smooth.comp (contDiff_const.prodMk contDiff_id)
  unitary_det x := U.unitary_det (r,x)

theorem parameterSlice_current (U : SmoothSU3 VariationChart) (r : ℝ) (x a : Space3) :
    current (parameterSlice U r) x a = current U (r,x) (0,a) := by
  let L : Space3 →L[ℝ] VariationChart := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
  have hL : HasFDerivAt (fun y : Space3 => (r,y)) L x :=
    (hasFDerivAt_const r x).prodMk (hasFDerivAt_id x)
  have hU := (U.smooth.differentiable (by decide) (r,x)).hasFDerivAt
  have he : dM (fun y => U.field (r,y)) x a = dM U.field (r,x) (0,a) := by
    change fderiv ℝ (U.field ∘ fun y : Space3 => (r,y)) x a = _
    rw [(hU.comp x hL).fderiv]
    rfl
  unfold current
  change invField U (r,x) * dM (fun y => U.field (r,y)) x a =
    invField U (r,x) * dM U.field (r,x) (0,a)
  rw [he]

theorem pwBoxAction_slice_eq_boxWZ (U : SmoothSU3 VariationChart) (r : ℝ) (a b : Space3) :
    pwBoxAction (parameterSlice U r) a b = boxWZ U a b r := by
  unfold pwBoxAction pwBoxDensity boxWZ chartCube cubeDensity
  simp only [parameterSlice_current,liftBasis]

end SAQG.Foundation.WessZumino
