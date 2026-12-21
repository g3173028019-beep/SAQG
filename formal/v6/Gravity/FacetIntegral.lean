import Gravity.LinearJump
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Analytic facet integration near a hinge interior. The chosen supported
cross-section is an outward half-strip with width R, measured s=0 at the hinge
and +s into the facet, and a transverse compactly tested area measure. Fubini
normalization/summing over arbitrary simplex endpoints is still to be derived
for the actual mesh. -/
namespace SAQG.Sections.Gravity
noncomputable section
open MeasureTheory Set SAQG.Gravity
open scoped Interval

/-- Integration in the coordinate directed into the facet from the hinge.
The outward conormal has opposite orientation. Since the vector components
are constant on a flat facet, no bulk derivative survives. -/
theorem supported_boundary_ftc {R : ℝ} (φ dφ : ℝ → ℝ) (flux : ℝ)
    (hf : ∀ x ∈ uIcc 0 R, HasDerivAt φ (dφ x) x)
    (hi : IntervalIntegrable dφ volume 0 R) (far : φ R=0) :
    - (∫ x in 0..R, flux*dφ x) = flux*φ 0 := by
  rw [intervalIntegral.integral_const_mul,
       intervalIntegral.integral_eq_sub_of_hasDerivAt hf hi,far]
  ring

/-- Product collar of the hinge interior, with arbitrary transverse tested
 area. The assumptions name actual test derivatives and support, not an
 assumed identity between a metric distribution and hinge holonomy. -/
structure CollarTest (X : Type) [MeasurableSpace X] where
  width : ℝ
  positive_width : 0<width
  measure : Measure X
  φ : X → ℝ → ℝ
  dφ : X → ℝ → ℝ
  deriv : ∀ y x, x∈uIcc 0 width → HasDerivAt (φ y) (dφ y x) x
  integrable : ∀ y, IntervalIntegrable (dφ y) volume 0 width
  farZero : ∀ y, φ y width=0

def CollarTest.hingeIntegral {X : Type} [MeasurableSpace X] (test : CollarTest X) : ℝ :=
  ∫ y, test.φ y 0 ∂test.measure

def CollarTest.curvaturePair {X : Type} [MeasurableSpace X] (test : CollarTest X) (out : ℝ) : ℝ :=
  ∫ y, - (∫ s in 0..test.width, out*test.dφ y s) ∂test.measure

theorem collar_boundary_realized {X : Type} [MeasurableSpace X] (test : CollarTest X) (out : ℝ) :
    test.curvaturePair out=out*test.hingeIntegral := by
  unfold CollarTest.curvaturePair CollarTest.hingeIntegral
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with y
  exact supported_boundary_ftc _ _ out (test.deriv y) (test.integrable y) (test.farZero y)

section Star
variable {T H X : Type} [MeasurableSpace X]

/-- Local support around disjoint hinge interiors. Each parallel collar around
a hinge is cut off before the rest of the simplex boundary. The same induced
hinge measure and test trace are used on every incident collar. Fields listed
on nonincident indices are taken zero by this data's geometry. -/
structure AnalyticLinearStar where
  facets : List T
  hinges : List H
  side : T → H → Side
  future : T → H → MetricJet ℝ
  past : T → H → MetricJet ℝ
  tangential : ∀ t h, (future t h).p11=(past t h).p11
  collar : T → H → CollarTest X
  hingeMeasure : H → ℝ
  commonTrace : ∀ t h, (collar t h).hingeIntegral=hingeMeasure h
  incidence : T → H → Prop
  zeroOutside : ∀ t h, ¬ incidence t h → (future t h).p01=(past t h).p01

def AnalyticLinearStar.opticalFlux (D : AnalyticLinearStar (T:=T) (H:=H) (X:=X))
    (t : T) (h : H) :=
  outwardReading (D.side t h) ((D.future t h).p01-(D.past t h).p01)

def AnalyticLinearStar.curvatureFacet (D : AnalyticLinearStar (T:=T) (H:=H) (X:=X))
    (t : T) :=
  tot D.hinges (fun h => (D.collar t h).curvaturePair (D.opticalFlux t h))

def AnalyticLinearStar.asDeveloped (D : AnalyticLinearStar (T:=T) (H:=H) (X:=X)) :
    DevelopedLinearStar (K:=ℝ) T H where
  facets := D.facets
  hinges := D.hinges
  side := D.side
  future := D.future
  past := D.past
  tangential := D.tangential
  measureTest := D.hingeMeasure
  facetDistribution := D.curvatureFacet
  orientedStokes := by
    intro t
    unfold AnalyticLinearStar.curvatureFacet
    apply tot_ext
    intro h
    rw [collar_boundary_realized,D.commonTrace]
    rfl

/-- Actual integration and actual first-order transport now share one input
with no facet-Stokes hypothesis. Scope is smooth compact tests decomposed
into product collars near open hinge interiors. -/
theorem analytic_hinge_identity (D : AnalyticLinearStar (T:=T) (H:=H) (X:=X)) :
    tot D.facets D.curvatureFacet =
      2*tot D.hinges (fun h => -(D.asDeveloped.actualHolonomy (1/2) h).dv.axis*D.hingeMeasure h) := by
  exact actual_flat_linear_pairing D.asDeveloped (1/2) (by norm_num)
end Star
end
end SAQG.Sections.Gravity
