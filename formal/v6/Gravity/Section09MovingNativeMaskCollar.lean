import Gravity.Section09MovingCompactCollars
import Gravity.Section09HamiltonForwardAtlas

/-! The supported sites in the compact-open theorem are the actual
normalized native mode of the manuscript's mask, not all periodic copies.
Both transported sites use that very same integer lattice lift. -/
noncomputable section
open scoped Topology ContDiff
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9

variable {ι : Type*} {O : ι→Set Spacetime}
variable {A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing}

def actualNativeMaskSites (C : NativeMaskChart (physicalChartDomains O)) : Set MovingInput :=
  hNormalizedSite '' closedBall C.center C.bump.rOut

theorem actual_native_mask_sites_compact (C : NativeMaskChart (physicalChartDomains O)) :
    IsCompact (actualNativeMaskSites C) := by
  apply (isCompact_closedBall _ _).image
  exact spacetimeChart.symm.continuous.prodMk continuous_const

/-- Once the direct common-window theorem has supplied the fixed open
collars and the image inclusions for each nearby current state, any actual
periodic support point reads the very same Valid Site at its base,
forward and backward representatives. -/
theorem original_actual_registration_reads_one_moving_valid_site
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (C : NativeMaskChart (physicalChartDomains O)) (L : Site MovingInput)
    (V : Set MovingInput) (ψ Φ : Coord→Coord)
    (gearψ : ∀ k x,ψ (x+latticeVector k)=ψ x+latticeVector k)
    (gearΦ : ∀ k x,Φ (x+latticeVector k)=Φ x+latticeVector k)
    (a : L.Valid V)
    (base : actualNativeMaskSites C⊆V)
    (advance : MapsTo (hActualAxialMap ψ) (actualNativeMaskSites C) V)
    (retreat : MapsTo (hActualAxialMap Φ) (actualNativeMaskSites C) V)
    {x : Coord} (hx : x∈tsupport (atlasWeight (physicalChartDomains O) A C)) :
    ∃ k : Lattice,
      hNormalizedSite (x-latticeVector k)∈V ∧
      hNormalizedSite (ψ x-latticeVector k)∈V ∧
      hNormalizedSite (Φ x-latticeVector k)∈V ∧
      L.Domain (hNormalizedSite (x-latticeVector k)) ∧
      L.Domain (hNormalizedSite (ψ x-latticeVector k)) ∧
      L.Domain (hNormalizedSite (Φ x-latticeVector k)) ∧
      hActualAxialMap ψ (hNormalizedSite (x-latticeVector k)) =
        hNormalizedSite (ψ x-latticeVector k) ∧
      hActualAxialMap Φ (hNormalizedSite (x-latticeVector k)) =
        hNormalizedSite (Φ x-latticeVector k) := by
  obtain ⟨k,hk⟩ := closed_mask_support_inside_own_translates (physicalChartDomains O) A C hx
  let q := hNormalizedSite (x-latticeVector k)
  have mem : q∈actualNativeMaskSites C := ⟨_,hk,rfl⟩
  have read (f : Coord→Coord) (F : ∀ k x,f (x+latticeVector k)=f x+latticeVector k) :
      hActualAxialMap f q = hNormalizedSite (f x-latticeVector k) := by
    have R := F k (x-latticeVector k)
    rw [sub_add_cancel] at R
    rw [show q=hNormalizedSite (x-latticeVector k) from rfl,
      original_Hamilton_normalized_moved_site,eq_sub_of_add_eq R.symm]
  have P := read ψ gearψ
  have Q := read Φ gearΦ
  have q₀ := base mem
  have q₁ := advance mem
  have q₂ := retreat mem
  rw [P] at q₁
  rw [Q] at q₂
  exact ⟨k,q₀,q₁,q₂,(a.2 _ q₀).1,(a.2 _ q₁).1,(a.2 _ q₂).1,P,Q⟩

#print axioms actual_native_mask_sites_compact
#print axioms original_actual_registration_reads_one_moving_valid_site
end SAQG.Sections.Gravity.Smooth9.RingMask
