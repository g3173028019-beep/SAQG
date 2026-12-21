import Gravity.Section27ActualNativeCovectors
import Gravity.Section27ConcreteCapFields
import Gravity.Section27WeldMetric
import Gravity.Section27CapInverse

/-! Native inverse coefficients for the actual compactly restricted
scalar atlas. These are computed from the source cap cofactor and
crossing weld metric, and from the true flat signed coordinate charts.
No area transport or arbitrary mixed overlap equality is asserted. -/
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen
open LocalPoincare

local instance traceCoefficientsMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance traceCoefficientsBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

def actualNativeInverseTriple (j : ActualScalarChart) (z : ℝ×ℝ) : ℝ×ℝ×ℝ :=
  match j with
  | .cap _ => (concreteCapHi z 0 0,concreteCapHi z 0 1,concreteCapHi z 1 1)
  | .flat _ => (1,0,1)
  | .edge _ _ => (1,0,1)
  | .weld _ => (4*cornerRad z,0,4*cornerRad z)

theorem actual_native_inverse_triple_continuous (j : ActualScalarChart) :
    Continuous (actualNativeInverseTriple j) := by
  cases j with
  | cap v =>
      change Continuous (fun z : ℝ×ℝ => (concreteCapHi z 0 0,concreteCapHi z 0 1,concreteCapHi z 1 1))
      exact (actual_concrete_cap_Hi_contDiff 0 0).continuous.prodMk
        ((actual_concrete_cap_Hi_contDiff 0 1).continuous.prodMk
          (actual_concrete_cap_Hi_contDiff 1 1).continuous)
  | flat s => exact continuous_const
  | edge k s => exact continuous_const
  | weld v =>
      unfold actualNativeInverseTriple cornerRad cornerNormSq
      fun_prop

theorem actual_native_inverse_triple_positive (j : ActualScalarChart) {z : ℝ×ℝ}
    (hz : z∈actualScalarChartDomain j) :
    let T := actualNativeInverseTriple j z
    0<T.1 ∧ 0<T.1*T.2.2-T.2.1^2 := by
  cases j with
  | cap v =>
      change 0<concreteCapMetric z capE₁ capE₁/concreteCapAreaDet z ∧
        0<concreteCapMetric z capE₁ capE₁/concreteCapAreaDet z*
        (concreteCapMetric z capE₀ capE₀/concreteCapAreaDet z)-
        (-concreteCapMetric z capE₀ capE₁/concreteCapAreaDet z)^2
      have hd := actual_cap_area_det_positive z
      have he : (capE₁ : ℝ×ℝ) ≠ 0 := by
        intro h
        have H := congrArg Prod.snd h
        norm_num [capE₁] at H
      refine ⟨div_pos (actual_concrete_cap_metric_positive z capE₁ he) hd,?_⟩
      have hid : concreteCapMetric z capE₁ capE₁/concreteCapAreaDet z*
          (concreteCapMetric z capE₀ capE₀/concreteCapAreaDet z)-
          (-concreteCapMetric z capE₀ capE₁/concreteCapAreaDet z)^2 =
          1/concreteCapAreaDet z := by
        field_simp [hd.ne']
        unfold concreteCapAreaDet
        ring
      rw [hid]
      exact one_div_pos.mpr hd
  | flat s => norm_num [actualNativeInverseTriple]
  | edge k s => norm_num [actualNativeInverseTriple]
  | weld v =>
      have h : weldAnnulusLower<cornerRad z := hz.1
      have hL : 0≤weldAnnulusLower := sq_nonneg _
      simp only [actualNativeInverseTriple,zero_pow (by decide : 2≠0),sub_zero]
      exact ⟨mul_pos (by norm_num) (hL.trans_lt h),
        mul_pos (mul_pos (by norm_num) (hL.trans_lt h)) (mul_pos (by norm_num) (hL.trans_lt h))⟩

theorem actual_trace_cap_quadratic (v : Bool×Bool) (z p : ℝ×ℝ) :
    let T := actualNativeInverseTriple (.cap v) z
    dirichletQuad T.1 T.2.1 T.2.2 p.1 p.2 = actualCapInverseEnergy z p := by rfl

theorem actual_trace_weld_quadratic (v : Bool×Bool) (z p : ℝ×ℝ)
    (hz : z∈actualScalarChartDomain (.weld v)) :
    let T := actualNativeInverseTriple (.weld v) z
    dirichletQuad T.1 T.2.1 T.2.2 p.1 p.2=(oldWeldChartWeight z)⁻¹*flatDot p p :=
  actual_old_weld_inverse_quadratic z p ((sq_nonneg _ : 0≤weldAnnulusLower).trans_lt hz.1)

def actualRestrictedCoordinateScalar (A : ActualCovectorPatch)
    (f : (ℝ×ℝ)→ℝ) : FourCoreScreen→ℝ :=
  A.region.indicator (f ∘ A.coord)

theorem actual_restricted_coordinate_scalar_measurable (A : ActualCovectorPatch)
    (f : (ℝ×ℝ)→ℝ) (hf : Continuous f) : Measurable (actualRestrictedCoordinateScalar A f) := by
  classical
  change Measurable (A.region.piecewise (f ∘ A.coord) (fun _=>0))
  exact (hf.continuousOn.comp A.coordContinuous (mapsTo_univ _ _)).measurable_piecewise
    continuousOn_const A.openRegion.measurableSet

theorem actual_restricted_coordinate_scalar_bounded (A : ActualCovectorPatch)
    (f : (ℝ×ℝ)→ℝ) (hf : Continuous f) :
    ∃ C≥0,∀ x,|actualRestrictedCoordinateScalar A f x|≤C := by
  obtain ⟨C,hC⟩ := A.coordinatesCompact.bddAbove_image hf.abs.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x=>?_⟩
  by_cases hx : x∈A.region
  · rw [actualRestrictedCoordinateScalar,indicator_of_mem hx]
    exact (hC ⟨A.coord x,A.coordRange hx,rfl⟩).trans (le_max_left _ _)
  · rw [actualRestrictedCoordinateScalar,indicator_of_notMem hx,abs_zero]
    exact le_max_right _ _

def actualTraceA (A : ActualCovectorPatch) : FourCoreScreen→ℝ :=
  actualRestrictedCoordinateScalar A (fun z=>(actualNativeInverseTriple A.chart z).1)

def actualTraceB (A : ActualCovectorPatch) : FourCoreScreen→ℝ :=
  actualRestrictedCoordinateScalar A (fun z=>(actualNativeInverseTriple A.chart z).2.1)

def actualTraceC (A : ActualCovectorPatch) : FourCoreScreen→ℝ :=
  actualRestrictedCoordinateScalar A (fun z=>(actualNativeInverseTriple A.chart z).2.2)

theorem actual_trace_coefficients_measurable (A : ActualCovectorPatch) :
    Measurable (actualTraceA A) ∧ Measurable (actualTraceB A) ∧ Measurable (actualTraceC A) := by
  have h := actual_native_inverse_triple_continuous A.chart
  exact ⟨actual_restricted_coordinate_scalar_measurable A _ h.fst,
    actual_restricted_coordinate_scalar_measurable A _ h.snd.fst,
    actual_restricted_coordinate_scalar_measurable A _ h.snd.snd⟩

theorem actual_trace_coefficients_bounded (A : ActualCovectorPatch) :
    (∃ C≥0,∀ x,|actualTraceA A x|≤C) ∧ (∃ C≥0,∀ x,|actualTraceB A x|≤C) ∧
      (∃ C≥0,∀ x,|actualTraceC A x|≤C) := by
  have h := actual_native_inverse_triple_continuous A.chart
  exact ⟨actual_restricted_coordinate_scalar_bounded A _ h.fst,
    actual_restricted_coordinate_scalar_bounded A _ h.snd.fst,
    actual_restricted_coordinate_scalar_bounded A _ h.snd.snd⟩

theorem actual_trace_coefficients_positive (A : ActualCovectorPatch)
    {x : FourCoreScreen} (hx : x∈A.region) :
    0<actualTraceA A x ∧ 0<actualTraceA A x*actualTraceC A x-(actualTraceB A x)^2 := by
  simpa only [actualTraceA,actualTraceB,actualTraceC,actualRestrictedCoordinateScalar,
    indicator_of_mem hx,Function.comp_apply] using
    actual_native_inverse_triple_positive A.chart (A.compactInDomain (A.coordRange hx))

#print axioms actual_native_inverse_triple_continuous
#print axioms actual_native_inverse_triple_positive
#print axioms actual_trace_cap_quadratic
#print axioms actual_trace_weld_quadratic
#print axioms actual_restricted_coordinate_scalar_measurable
#print axioms actual_restricted_coordinate_scalar_bounded
#print axioms actual_trace_coefficients_measurable
#print axioms actual_trace_coefficients_bounded
#print axioms actual_trace_coefficients_positive
end SAQG.Full.Gravity.ProductScreen
end
