import Gravity.ReggeDistribution

/-! Finite multi-chart version of the weak limit. Each real localized test
has its own affine mesh, compact support, and derivative bound. The
per-chart finite collar identification remains a geometric equality,
while the convergence of its tested sum is derived. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar MeasureTheory GeodesicEdge SAQG.Gravity
open scoped Topology ContDiff
noncomputable section

structure TestedBulkPatch where
  inverse : Fin 4 → Fin 4 → ℝ
  cell : ℕ → Coord → AffineCell
  metric : Coord → EdgeMetric Coord
  chart : Set Coord
  test : Coord → ℝ
  L : ℝ
  C : ℝ
  L_nonneg : 0≤L
  C_nonneg : 0≤C
  continuous : Continuous metric
  components : ∀ i j : Fin 4, ContDiff ℝ 2 (fun x => metric x (axis i) (axis j))
  symmetric : ∀ x u v, metric x u v=metric x v u
  lipschitz : metricLipschitzOn metric chart L
  testSmooth : ContDiff ℝ 2 test
  testCompact : HasCompactSupport test
  refinement : TestedRefinement cell chart test C
  measurableInterp : ∀ n i j, Measurable (fun x => selectedInterpolation cell metric n x (axis i) (axis j))

def TestedBulkPatch.weakValue (P : TestedBulkPatch) (n : ℕ) : ℝ :=
  weakFlatScalar P.inverse (fun x i j => selectedInterpolation P.cell P.metric n x (axis i) (axis j)) P.test

def TestedBulkPatch.smoothValue (P : TestedBulkPatch) : ℝ :=
  ∫ x, classicalFlatScalar P.inverse (fun y i j => P.metric y (axis i) (axis j)) x*P.test x

theorem TestedBulkPatch.weakLimit (P : TestedBulkPatch) :
    Tendsto P.weakValue atTop (𝓝 P.smoothValue) :=
  bulk_weak_interpolation P.inverse P.cell P.metric P.chart P.test P.L P.C
    P.L_nonneg P.C_nonneg P.continuous P.components P.symmetric P.lipschitz P.testSmooth
    P.testCompact P.refinement P.measurableInterp

private theorem finite_patch_limit {U : Type} (chart : List U) (P : U → TestedBulkPatch) :
    Tendsto (fun n => tot chart (fun i => (P i).weakValue n))
      atTop (𝓝 (tot chart (fun i => (P i).smoothValue))) := by
  induction chart with
  | nil => exact tendsto_const_nhds
  | cons i tl ih =>
    exact (P i).weakLimit.add ih

theorem partition_bulk_from_affine_tests {U T H X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (A : ℕ → PartitionedStar U T H X Y) (charts : List U)
    (sameCharts : ∀ n, (A n).charts=charts)
    (tests : U → TestedBulkPatch)
    (collarIdentity : ∀ n p,
      tot ((A n).patch p).facets ((A n).patch p).curvatureFacet=(tests p).weakValue n) :
    converges (fun n => tot (A n).hinges (A n).flatTerm)
      (tot charts (fun p => (tests p).smoothValue)) := by
  apply partitioned_flat_weak
  have he : (fun n => tot (A n).charts (fun p => tot ((A n).patch p).facets ((A n).patch p).curvatureFacet)) =
      fun n => tot charts (fun p => (tests p).weakValue n) := by
    funext n
    rw [sameCharts]
    exact tot_ext _ _ _ (collarIdentity n)
  rw [he]
  exact finite_patch_limit charts tests

end
end SAQG.Sections.Gravity.ReggeInterpolation
