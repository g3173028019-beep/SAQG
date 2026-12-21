import Gravity.ReggePartitionBulk

/-! Populate the manuscript's existing real RegisteredPartition bulk-limit
field from actual chart interpolants of the registered sampled geometry.
Only the exact finite-scale collar identification remains geometric input. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory SAQG.Gravity
open scoped Topology
noncomputable section

structure AffineRegisteredBulk (U T X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (R : SampledHistory (K:=ℝ)) where
  patch : (n : ℕ) → ℝ → ℝ → PartitionedStar U T (R.H n) X Y
  sameHinges : ∀ n t r, (patch n t r).hinges=(R.mesh n t).hinges
  radius : ℝ
  charts : ℝ → ℝ → List U
  tests : ℝ → ℝ → U → TestedBulkPatch
  sameCharts : ∀ n t r, 0<r → r≤radius → (patch n t r).charts=charts t r
  collarIdentity : ∀ n t r, 0<r → r≤radius → ∀ p,
    tot ((patch n t r).patch p).facets ((patch n t r).patch p).curvatureFacet=
      (tests t r p).weakValue n

def AffineRegisteredBulk.smoothLimit {U T X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {R : SampledHistory (K:=ℝ)} (P : AffineRegisteredBulk U T X Y R) (t r : ℝ) : ℝ :=
  tot (P.charts t r) (fun p => (P.tests t r p).smoothValue)

theorem AffineRegisteredBulk.bulkWeak {U T X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {R : SampledHistory (K:=ℝ)} (P : AffineRegisteredBulk U T X Y R) (t r : ℝ)
    (hr : 0<r) (hr' : r≤P.radius) :
    Tendsto (fun n => tot (P.patch n t r).charts
      (fun p => tot ((P.patch n t r).patch p).facets ((P.patch n t r).patch p).curvatureFacet))
      atTop (𝓝 (P.smoothLimit t r)) := by
  have h (ls : List U) : Tendsto (fun n => tot ls (fun p => (P.tests t r p).weakValue n))
      atTop (𝓝 (tot ls (fun p => (P.tests t r p).smoothValue))) := by
    induction ls with
    | nil => exact tendsto_const_nhds
    | cons p rest hi => exact (P.tests t r p).weakLimit.add hi
  have he : (fun n => tot (P.patch n t r).charts
      (fun p => tot ((P.patch n t r).patch p).facets ((P.patch n t r).patch p).curvatureFacet)) =
      fun n => tot (P.charts t r) (fun p => (P.tests t r p).weakValue n) := by
    funext n
    rw [P.sameCharts n t r hr hr']
    exact tot_ext _ _ _ (P.collarIdentity n t r hr hr')
  rw [he]
  exact h (P.charts t r)

def AffineRegisteredBulk.toRegisteredPartition {U T X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {R : SampledHistory (K:=ℝ)} (P : AffineRegisteredBulk U T X Y R) :
    RegisteredPartition U T X Y R where
  patch := P.patch
  sameHinges := P.sameHinges
  limit := P.smoothLimit
  chartRadius := P.radius
  bulkWeak := P.bulkWeak

end
end SAQG.Sections.Gravity.ReggeInterpolation
