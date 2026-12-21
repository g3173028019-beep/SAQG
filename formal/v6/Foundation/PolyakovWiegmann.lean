import Foundation.PolyakovWiegmannAlgebra
import Foundation.VectorGaugeCurvature
import Foundation.WessZuminoVariation

/-! Genuine smooth SU(3) multiplication, inversion, conjugation, and
its signed local Cartan three-form transgression. Neither global
extension independence nor a connection-dependent WZW boundary
completion is implied. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def smoothProduct (U V : SmoothSU3 E) : SmoothSU3 E where
  field x := U.field x * V.field x
  smooth := U.smooth.mul V.smooth
  unitary_det x := mul_mem (U.unitary_det x) (V.unitary_det x)

theorem smoothProduct_inverse (U V : SmoothSU3 E) (x : E) :
    invField (smoothProduct U V) x = invField V x * invField U x := by
  change star (U.field x * V.field x) = star (V.field x) * star (U.field x)
  rw [star_mul]

theorem current_smoothProduct (U V : SmoothSU3 E) (x a : E) :
    current (smoothProduct U V) x a =
      vectorAd (inverseGauge V) x (current U x a + gaugeRightCurrent V x a) := by
  unfold current
  change invField (smoothProduct U V) x * dM (fun y => U.field y * V.field y) x a = _
  rw [smoothProduct_inverse,dM_mul (U.smooth.differentiable (by decide) x)
    (V.smooth.differentiable (by decide) x),vectorAd_add]
  unfold vectorAd gaugeRightCurrent
  rw [inverseGauge_invField]
  change invField V x * invField U x * (U.field x * dM V.field x a + dM U.field x a * V.field x) =
    invField V x * (invField U x * dM U.field x a) * V.field x +
      invField V x * (dM V.field x a * invField V x) * V.field x
  have h₁ : invField V x * invField U x * (U.field x * dM V.field x a) =
      invField V x * dM V.field x a := by
    simp only [mul_assoc]
    rw [← mul_assoc (invField U x) (U.field x),invField_left,one_mul]
  have h₂ : invField V x * (dM V.field x a * invField V x) * V.field x =
      invField V x * dM V.field x a := by
    simp only [mul_assoc,invField_left,mul_one]
  rw [mul_add,h₁,h₂]
  simp only [mul_assoc, add_comm]

theorem current_inverseGauge (U : SmoothSU3 E) (x a : E) :
    current (inverseGauge U) x a = -gaugeRightCurrent U x a := by
  change invField (inverseGauge U) x * dM (invField U) x a = _
  rw [inverseGauge_invField,inverse_variation,mul_neg]
  unfold current gaugeRightCurrent
  simp only [← mul_assoc,invField_right,one_mul]

theorem cartan_vectorAd (G : SmoothSU3 E) (x : E) (A B C : Mat3) :
    cartan (vectorAd G x A) (vectorAd G x B) (vectorAd G x C) = cartan A B C := by
  unfold cartan
  rw [← vectorAd_comm, ← vectorAd_mul, vectorAd_trace]

theorem traceWedgeCube_vectorAd (G : SmoothSU3 E) (x : E) (A B C : Mat3) :
    traceWedgeCube (vectorAd G x A) (vectorAd G x B) (vectorAd G x C) =
      traceWedgeCube A B C := by
  rw [traceWedgeCube_eq,traceWedgeCube_eq,cartan_vectorAd]

theorem cubeDensity_inverseGauge (U : SmoothSU3 E) (a b c x : E) :
    cubeDensity (inverseGauge U) a b c x = -cubeDensity U a b c x := by
  unfold cubeDensity
  simp only [current_inverseGauge,gaugeRightCurrent_is_ad, traceWedgeCube_eq,cartan_neg_all,
    cartan_vectorAd,mul_neg]

noncomputable def pwTwoForm (U V : SmoothSU3 E) (a b x : E) : ℂ :=
  pwTracePair (current U x a) (gaugeRightCurrent V x b) -
    pwTracePair (current U x b) (gaugeRightCurrent V x a)

noncomputable def pwExterior (U V : SmoothSU3 E) (a b c x : E) : ℂ :=
  dC (pwTwoForm U V b c) x a + dC (pwTwoForm U V c a) x b + dC (pwTwoForm U V a b) x c

theorem gaugeRightCurrent_contDiff_one (V : SmoothSU3 E) (a : E) :
    ContDiff ℝ 1 (fun x => gaugeRightCurrent V x a) :=
  (dM_contDiff_one V a).mul ((invField_smooth V).of_le (by decide))

theorem pwTwoForm_contDiff_one (U V : SmoothSU3 E) (a b : E) :
    ContDiff ℝ 1 (pwTwoForm U V a b) := by
  unfold pwTwoForm pwTracePair
  exact (traceCLM.contDiff.comp ((current_contDiff_one U a).mul
    (gaugeRightCurrent_contDiff_one V b))).sub
      (traceCLM.contDiff.comp ((current_contDiff_one U b).mul
        (gaugeRightCurrent_contDiff_one V a)))

noncomputable def dRight (V : SmoothSU3 E) (x a b : E) : Mat3 :=
  dM (fun y => gaugeRightCurrent V y b) x a

theorem dC_sub {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : E) :
    dC (fun y => f y-g y) x a = dC f x a - dC g x a := by
  change fderiv ℝ (f-g) x a = _
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl

theorem pwPair_derivative {f g : E → Mat3} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : E) :
    dC (fun y => pwTracePair (f y) (g y)) x a =
      pwTracePair (f x) (dM g x a) + pwTracePair (dM f x a) (g x) := by
  unfold pwTracePair
  rw [dC_trace (f := fun y => f y*g y) (hf.mul hg),dM_mul hf hg,Matrix.trace_add]

theorem pwTwoForm_derivative (U V : SmoothSU3 E) (a b x v : E) :
    dC (pwTwoForm U V a b) x v =
      pwTracePair (current U x a) (dRight V x v b) +
      pwTracePair (dcurrent U x v a) (gaugeRightCurrent V x b) -
      (pwTracePair (current U x b) (dRight V x v a) +
        pwTracePair (dcurrent U x v b) (gaugeRightCurrent V x a)) := by
  let L := fun v => (current_contDiff_one U v).differentiable (by decide) x
  let R := fun v => (gaugeRightCurrent_contDiff_one V v).differentiable (by decide) x
  have D (p q : E) : DifferentiableAt ℝ (fun y => pwTracePair (current U y p) (gaugeRightCurrent V y q)) x :=
    traceCLM.differentiableAt.comp x ((L p).mul (R q))
  unfold pwTwoForm
  rw [dC_sub (D a b) (D b a),pwPair_derivative (L a) (R b),pwPair_derivative (L b) (R a)]
  rfl

theorem pwExterior_signed (U V : SmoothSU3 E) (a b c x : E) :
    pwExterior U V a b c x = -pwMixed (current U x) (gaugeRightCurrent V x) a b c := by
  have h : pwExterior U V a b c x =
    pwTracePair (dcurrent U x a b-dcurrent U x b a) (gaugeRightCurrent V x c) +
    pwTracePair (dcurrent U x b c-dcurrent U x c b) (gaugeRightCurrent V x a) +
    pwTracePair (dcurrent U x c a-dcurrent U x a c) (gaugeRightCurrent V x b) -
    (pwTracePair (current U x a) (dRight V x b c-dRight V x c b) +
    pwTracePair (current U x b) (dRight V x c a-dRight V x a c) +
    pwTracePair (current U x c) (dRight V x a b-dRight V x b a)) := by
    simp only [pwExterior,pwTwoForm_derivative,pwTracePair_sub_left,pwTracePair_sub_right]
    ring
  have hR (p q : E) : dRight V x p q-dRight V x q p =
      comm (gaugeRightCurrent V x p) (gaugeRightCurrent V x q) :=
    rightMaurerCartan V x p q
  rw [h,maurerCartan,maurerCartan,maurerCartan,hR,hR,hR]
  simp only [pwMixed,pwTracePair_neg_left]
  ring

/-- Standard local Polyakov–Wiegmann sign for
Ω(U)=tr((U⁻¹dU)^3), B(U,V)=tr(U⁻¹dU∧dV V⁻¹):
Ω(UV)=Ω(U)+Ω(V)−3 dB(U,V). -/
theorem polyakovWiegmann_pointwise (U V : SmoothSU3 E) (a b c x : E) :
    cubeDensity (smoothProduct U V) a b c x =
      cubeDensity U a b c x + cubeDensity V a b c x - 3*pwExterior U V a b c x := by
  unfold cubeDensity
  simp only [current_smoothProduct,traceWedgeCube_vectorAd]
  rw [traceWedgeCube_sum (current U x) (gaugeRightCurrent V x),pwExterior_signed]
  simp only [gaugeRightCurrent_is_ad,traceWedgeCube_vectorAd]
  ring

theorem vectorGauge_as_products (G U : SmoothSU3 E) :
    vectorGauge G U = smoothProduct (smoothProduct G U) (inverseGauge G) := rfl

/-- The local conjugation transgression. The exact 2-form is
B(G,U)+B(GU,G⁻¹); a gauge connection adds different terms, not
supplied by this ordinary three-form identity. -/
theorem polyakovWiegmann_conjugation (G U : SmoothSU3 E) (a b c x : E) :
    cubeDensity (vectorGauge G U) a b c x =
      cubeDensity U a b c x - 3*(pwExterior G U a b c x +
        pwExterior (smoothProduct G U) (inverseGauge G) a b c x) := by
  rw [vectorGauge_as_products,polyakovWiegmann_pointwise,polyakovWiegmann_pointwise G U,cubeDensity_inverseGauge]
  ring

end SAQG.Foundation.WessZumino
