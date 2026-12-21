import Foundation.GaugedWZCompensator
import Foundation.PolyakovWiegmannBox

/-! Actual local vector-gauged trace representative on an ordered
box: the verified ordinary cubic WZ integral plus the explicit
connection-dependent oriented face term. No global chain
trivialization or dynamics is postulated. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

abbrev BoxTwoForm := Space3 → Space3 → Space3 → ℂ

noncomputable def boxTwoFormFlux (F : BoxTwoForm) (a b : Space3) : ℂ :=
  ∑ i : Fin 3, ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      F (spaceBasis (i+1)) (spaceBasis (i+2)) (Fin.insertNth i (b i) x)) -
    ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      F (spaceBasis (i+1)) (spaceBasis (i+2)) (Fin.insertNth i (a i) x))

theorem boxTwoFormFlux_pw (U V : SmoothSU3 Space3) (a b : Space3) :
    boxTwoFormFlux (pwTwoForm U V) a b = pwBoundaryFlux U V a b := rfl

theorem boxTwoForm_face_integrable (F : BoxTwoForm) (hF : ∀ u v, Continuous (F u v))
    (a b : Space3) (i : Fin 3) (c : ℝ) :
    IntegrableOn (fun x => F (spaceBasis (i+1)) (spaceBasis (i+2)) (Fin.insertNth i c x))
      (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
  ((hF _ _).comp (continuous_const.finInsertNth i continuous_id)).continuousOn.integrableOn_compact
    isCompact_Icc

theorem boxTwoFormFlux_add (F H : BoxTwoForm) (hF : ∀ u v, Continuous (F u v))
    (hH : ∀ u v, Continuous (H u v)) (a b : Space3) :
    boxTwoFormFlux (fun u v x => F u v x + H u v x) a b =
      boxTwoFormFlux F a b + boxTwoFormFlux H a b := by
  unfold boxTwoFormFlux
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [integral_add (boxTwoForm_face_integrable F hF a b i (b i))
        (boxTwoForm_face_integrable H hH a b i (b i)),
      integral_add (boxTwoForm_face_integrable F hF a b i (a i))
        (boxTwoForm_face_integrable H hH a b i (a i))]
  ring

theorem boxTwoFormFlux_sub (F H : BoxTwoForm) (hF : ∀ u v, Continuous (F u v))
    (hH : ∀ u v, Continuous (H u v)) (a b : Space3) :
    boxTwoFormFlux (fun u v x => F u v x - H u v x) a b =
      boxTwoFormFlux F a b - boxTwoFormFlux H a b := by
  unfold boxTwoFormFlux
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [integral_sub (boxTwoForm_face_integrable F hF a b i (b i))
        (boxTwoForm_face_integrable H hH a b i (b i)),
      integral_sub (boxTwoForm_face_integrable F hF a b i (a i))
        (boxTwoForm_face_integrable H hH a b i (a i))]
  ring

theorem continuous_wedgeTrace {E : Type} [TopologicalSpace E] {ι : Type*}
    (F H : E → ι → Mat3) (hF : ∀ u, Continuous (fun x => F x u))
    (hH : ∀ u, Continuous (fun x => H x u)) (a b : ι) :
    Continuous (fun x => wedgeTrace (F x) (H x) a b) := by
  unfold wedgeTrace pwTracePair
  exact (traceCLM.continuous.comp ((hF a).mul (hH b))).sub
    (traceCLM.continuous.comp ((hF b).mul (hH a)))

theorem gaugeBoundaryCompensator_continuous (U : SmoothSU3 Space3) (A : ChartConnection Space3)
    (hA : ∀ u, Continuous (fun x => A x u)) (u v : Space3) :
    Continuous (gaugeBoundaryCompensator U A u v) := by
  have hJR (a : Space3) :
      Continuous (fun x => (current U x + gaugeRightCurrent U x) a) :=
    (current_contDiff_one U a).continuous.add (gaugeRightCurrent_contDiff_one U a).continuous
  have hInv : Continuous (invField (inverseGauge U)) := (invField_smooth (inverseGauge U)).continuous
  have hAU (a : Space3) :
      Continuous (fun x => adDirections (inverseGauge U) x (A x) a) :=
    (((invField_smooth U).continuous).mul (hA a)).mul hInv
  unfold gaugeBoundaryCompensator
  exact (continuous_wedgeTrace A _ hA hJR u v).add (continuous_wedgeTrace A _ hA hAU u v)

theorem gaugeBoundaryCompensator_flux_shift (G U : SmoothSU3 Space3) (A : ChartConnection Space3)
    (hA : ∀ u, Continuous (fun x => A x u)) (a b : Space3) :
    boxTwoFormFlux (gaugeBoundaryCompensator (vectorGauge G U) (gaugeConnection G A)) a b =
      boxTwoFormFlux (gaugeBoundaryCompensator U A) a b -
        (pwBoundaryFlux G U a b + pwBoundaryFlux (smoothProduct G U) (inverseGauge G) a b) := by
  let C := gaugeBoundaryCompensator U A
  let F := pwTwoForm G U
  let H := pwTwoForm (smoothProduct G U) (inverseGauge G)
  have he : gaugeBoundaryCompensator (vectorGauge G U) (gaugeConnection G A) =
      fun u v x => C u v x - (F u v x + H u v x) := by
    funext u v x
    have h := gaugeBoundaryCompensator_shift G U A u v x
    change gaugeBoundaryCompensator (vectorGauge G U) (gaugeConnection G A) u v x -
      C u v x = -(F u v x + H u v x) at h
    linear_combination h
  have hF (u v : Space3) : Continuous (F u v) := (pwTwoForm_contDiff_one G U u v).continuous
  have hH (u v : Space3) : Continuous (H u v) :=
    (pwTwoForm_contDiff_one (smoothProduct G U) (inverseGauge G) u v).continuous
  rw [he,boxTwoFormFlux_sub C (fun u v x => F u v x+H u v x)
    (gaugeBoundaryCompensator_continuous U A hA) (fun u v => (hF u v).add (hH u v)),
    boxTwoFormFlux_add F H hF hH]
  rfl

noncomputable def localVectorGaugedWZ (U : SmoothSU3 Space3) (A : ChartConnection Space3)
    (a b : Space3) : ℂ :=
  pwBoxAction U a b - 3 * boxTwoFormFlux (gaugeBoundaryCompensator U A) a b

theorem localVectorGaugedWZ_zero (U : SmoothSU3 Space3) (a b : Space3) :
    localVectorGaugedWZ U (fun _ _ => 0) a b = pwBoxAction U a b := by
  have h : gaugeBoundaryCompensator U (fun _ _ => 0) = fun _ _ _ => 0 := by
    funext u v x
    simp [gaugeBoundaryCompensator,wedgeTrace,pwTracePair]
  simp [localVectorGaugedWZ,h,boxTwoFormFlux]

/-- Local simultaneous vector-gauge invariance of the genuine
bulk integral plus six-face compensator. No conditions on the
gauge frame at faces are needed for this bare local identity.
Interactions/seams and global period quantization are separate. -/
theorem localVectorGaugedWZ_invariant (G U : SmoothSU3 Space3) (A : ChartConnection Space3)
    (hA : ∀ u, Continuous (fun x => A x u)) (a b : Space3) (hab : a ≤ b) :
    localVectorGaugedWZ (vectorGauge G U) (gaugeConnection G A) a b =
      localVectorGaugedWZ U A a b := by
  unfold localVectorGaugedWZ
  rw [polyakovWiegmann_conjugation_box G U a b hab,gaugeBoundaryCompensator_flux_shift G U A hA]
  ring

theorem localVectorGaugedWZ_invariant_specialConnection
    (G U : SmoothSU3 Space3) (A : SpecialUnitaryConnection Space3)
    (hA : ∀ u, Continuous (fun x => A.atPoint x u)) (a b : Space3) (hab : a ≤ b) :
    localVectorGaugedWZ (vectorGauge G U) (vectorGaugeOneForm G A).chart a b =
      localVectorGaugedWZ U A.chart a b :=
  localVectorGaugedWZ_invariant G U A.chart hA a b hab

end SAQG.Foundation.WessZumino
