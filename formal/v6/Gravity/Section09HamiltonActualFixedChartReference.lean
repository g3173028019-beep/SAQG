import Gravity.Section09HamiltonNormalizedDonorKernel

/-! The reference chart data are literal restrictions of the selected
physical reference X₀ and its carried profile R₀, not fitted fields. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

def actualFixedNativeDonorChartReference
    (X₀ : MovingInput→MovingInput) (R₀ : MovingInput→CorrectionBackgroundProfile)
    (V : Set TorusCover) (oV : IsOpen V) {Ω : Set MovingInput} (site : MapsTo hNormalizedSite V Ω)
    (x : ContDiffOn ℝ ∞ X₀ Ω) (r : ContDiffOn ℝ ∞ R₀ Ω) :
    FixedDonorChartReference := by
  have h : ContDiff ℝ ∞ hNormalizedSite := spacetimeChart.symm.contDiff.prodMk contDiff_const
  exact ⟨X₀ ∘ hNormalizedSite,R₀ ∘ hNormalizedSite,V,oV,
    x.comp h.contDiffOn site,r.comp h.contDiffOn site⟩

theorem original_actual_fixed_chart_reference_reads
    (X₀ : MovingInput→MovingInput) (R₀ : MovingInput→CorrectionBackgroundProfile)
    (V : Set TorusCover) (oV : IsOpen V) {Ω : Set MovingInput} (site : MapsTo hNormalizedSite V Ω)
    (x : ContDiffOn ℝ ∞ X₀ Ω) (r : ContDiffOn ℝ ∞ R₀ Ω) :
    let B := actualFixedNativeDonorChartReference X₀ R₀ V oV site x r
    B.sites=V ∧ B.base=X₀ ∘ hNormalizedSite ∧ B.normals=R₀ ∘ hNormalizedSite :=
  ⟨rfl,rfl,rfl⟩

#print axioms original_actual_fixed_chart_reference_reads
end SAQG.Sections.Gravity.Hamilton09
