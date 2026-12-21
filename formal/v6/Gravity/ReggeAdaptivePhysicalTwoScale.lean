import Gravity.ReggePhysicalLocalizedPacking
import Gravity.ReggeTaylorSampledLimit
import Gravity.ReggeTwoScaleLimit

/-! Apply the genuine physical quartic packing to the localized flat
comparison in §8.5. The hypotheses still exhibit the independent
normal-chart tasks: local nonlinear remainder, fixed-chart linear
limit, and smooth scalar-density remainder. The nonlinear refining
action limit is concluded, not posited. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes SAQG.Gravity.ReggeTwoScaleLimit
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {Q T E H : ℕ→Type} [∀ n,Fintype (H n)]

/-- The source nonlinear density, for example the actual geodesic quantity
`2 * area h * angle h`, is kept fixed across all chart comparisons. -/
def PhysicalFiniteRefinement.testedDensity (R : PhysicalFiniteRefinement Q T E H)
    (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) (density : ∀ n,H n→ℝ) (n : ℕ) : ℝ :=
  ∑ h : H n,φ (R.hingeSample z n h)*density n h

structure AdaptiveRadiusComparison (R : PhysicalFiniteRefinement Q T E H)
    (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) (density : ∀ n,H n→ℝ)
    (r B L Ccont bulk : ℝ) where
  J : Type
  finiteJ : Fintype J
  weight : J→Coord→ℝ
  chartFactor : J→ℝ
  linearDensity : J→(n : ℕ)→H n→ℝ
  chartLimit : J→ℝ
  positive : ∀ j n h,0≤weight j (R.hingeSample z n h)
  partition : ∀ n h,letI := finiteJ; ∑ j : J,weight j (R.hingeSample z n h)=1
  chartPositive : ∀ j,0≤chartFactor j
  chartUpper : ∀ j,chartFactor j≤L
  localRemainder : ∀ᶠ n in atTop,∀ j h,0<weight j (R.hingeSample z n h) →
    |density n h-linearDensity j n h|≤B*r^2*(chartFactor j*(R.registry n).localHingeScale h)^4
  chartWeak : ∀ j,Tendsto
    (fun n => ∑ h : H n,weight j (R.hingeSample z n h)*φ (R.hingeSample z n h)*linearDensity j n h)
    atTop (𝓝 (chartLimit j))
  continuumRemainder : letI := finiteJ; |(∑ j : J,chartLimit j)-bulk|≤Ccont*r^2

/-- No global max-scale hinge count, chart-overlap multiplicity or final
nonlinear mesh convergence is an input. At each fixed radius, independently
verified chart weak limits plus true local and continuum remainder
bounds are still necessary. -/
theorem physical_adaptive_partition_two_scale
    [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)]
    (R : PhysicalFiniteRefinement Q T E H) (z : ∀ n,H n→Ref 2)
    (φ : Coord→ℝ) (density : ∀ n,H n→ℝ)
    (C B F L Ccont bulk r₀ : ℝ) (hC : 0≤C) (hB : 0≤B) (hF : 0≤F) (hL : 0≤L)
    (hCcont : 0≤Ccont) (hr₀ : 0<r₀)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (φbound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (comparisons : ∀ r>0,r≤r₀→Nonempty (AdaptiveRadiusComparison R z φ density r B L Ccont bulk)) :
    Tendsto (R.testedDensity z φ density) atTop (𝓝 bulk) := by
  let W := physicalAdaptiveCountConstant C*(volume : Measure Coord).real U
  let Cmesh := (B*F*L^4)*W
  apply tendsto_of_localized_flat_limits atTop _ bulk Cmesh Ccont
  intro r hr
  let s := min r r₀
  have hs : 0<s := lt_min hr hr₀
  have hs₂ : s^2≤r^2 := pow_le_pow_left₀ hs.le (min_le_left _ _) 2
  obtain ⟨q⟩ := comparisons s hs (min_le_right _ _)
  letI : Fintype q.J := q.finiteJ
  let flat (n : ℕ) :=
    ∑ j : q.J,∑ h : H n,q.weight j (R.hingeSample z n h)*φ (R.hingeSample z n h)*q.linearDensity j n h
  refine ⟨flat,(∑ j : q.J,q.chartLimit j),
    tendsto_finsetSum Finset.univ (fun j _ => q.chartWeak j),?_,
    (q.continuumRemainder).trans (mul_le_mul_of_nonneg_left hs₂ hCcont)⟩
  filter_upwards [q.localRemainder] with n hn
  have Hp := physical_partition_weighted_remainder (R.registry n) (R.face n)
    (R.interiors_disjoint n) C B F L s hC hB hF hL (shape n) (z n) φ q.weight
    (fun j h => q.positive j n h) (q.partition n) (φbound n)
    q.chartFactor q.chartPositive q.chartUpper (density n) (fun j => q.linearDensity j n) hn
  have HV : (volume : Measure Coord).real (R.domain n)≤(volume : Measure Coord).real U :=
    measureReal_mono (scope n) hU.measure_lt_top.ne
  change |R.testedDensity z φ density n-flat n|≤_ at Hp
  have hsmall : |R.testedDensity z φ density n-flat n|≤Cmesh*s^2 :=
    Hp.trans ((mul_le_mul_of_nonneg_left HV (by positivity [physicalAdaptiveCountConstant_nonneg C])).trans_eq
      (by unfold Cmesh W; ring))
  have hM : 0≤Cmesh := by unfold Cmesh W; positivity [physicalAdaptiveCountConstant_nonneg C]
  exact hsmall.trans (mul_le_mul_of_nonneg_left hs₂ hM)

#print axioms physical_adaptive_partition_two_scale
end
end SAQG.Sections.Gravity.ReggeInterpolation
