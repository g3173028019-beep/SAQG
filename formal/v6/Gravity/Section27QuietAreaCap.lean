import Gravity.Section27QuietArea

/-! On a selected resolved cap the total quiet area is exactly the
pushforward of that cap's metric-determinant measure: no other cap
or flat exteriors contribute to a Borel subset of the actual cap. -/

noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

local instance : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance : BorelSpace FourCoreScreen := ⟨rfl⟩

def actualQuietCapPatch (v : Bool×Bool) : Set FourCoreScreen :=
  {p | actual_corner_dist_sq 8 8 v.1 v.2 p ≤ resolvedCutoffSquare}

theorem actual_quiet_cap_patch_measurable (v : Bool×Bool) :
    MeasurableSet (actualQuietCapPatch v) :=
  (isClosed_le (actual_corner_dist_sq_continuous 8 8 v.1 v.2)
    continuous_const).measurableSet

theorem actual_quiet_cap_patch_disjoint (v w : Bool×Bool) (h : v≠w) :
    Disjoint (actualQuietCapPatch v) (actualQuietCapPatch w) := by
  refine actual_four_core_screen_charts_disjoint v.1 v.2 w.1 w.2 ?_
  by_contra! hn
  exact h (Prod.ext hn.1 hn.2)

theorem actual_cartesian_cap_lands_in_its_patch (v : Bool×Bool) (z : ℝ×ℝ) :
    capCartesianToScreen v z∈actualQuietCapPatch v :=
  ((actual_four_core_screen_chart v.1 v.2).symm (clampCap z)).property

theorem actual_quiet_area_exact_over_cap
    (v : Bool×Bool) {B : Set FourCoreScreen} (hB : MeasurableSet B)
    (hsub : B⊆actualQuietCapPatch v) : actualFourCoreQuietArea B = concreteCapQuietArea v B := by
  have hcap (w : Bool×Bool) (hne : w≠v) : concreteCapQuietArea w B=0 := by
    rw [concreteCapQuietArea,Measure.map_apply
         (actual_cap_cartesian_to_screen_continuous w).measurable hB]
    have hz : capCartesianToScreen w ⁻¹' B = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact (Set.disjoint_left.mp (actual_quiet_cap_patch_disjoint w v hne))
        (actual_cartesian_cap_lands_in_its_patch w z) (hsub hz)
    rw [hz,measure_empty]
  have hflat (s : Bool) : concreteFlatQuietArea s B=0 := by
    rw [concreteFlatQuietArea,Measure.map_apply
        (actual_concrete_flat_sheet_continuous s).measurable hB,
        Measure.restrict_apply ((actual_concrete_flat_sheet_continuous s).measurable hB)]
    have hz : (concreteFlatSheet s ⁻¹' B ∩ flatAreaExterior s)=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hb,he⟩
      have hbad : resolvedCutoffSquare <
          actual_corner_dist_sq 8 8 v.1 v.2 (concreteFlatSheet s z) :=
        mem_iInter.mp he.2 v
      exact hbad.not_ge (hsub hb)
    rw [hz,measure_empty]
  rw [actualFourCoreQuietArea,Measure.add_apply,Measure.sum_apply _ hB,
    Measure.sum_apply _ hB,tsum_fintype,tsum_fintype]
  simp only [hflat,Finset.sum_const_zero,add_zero]
  exact Finset.sum_eq_single v (fun w _ hne=>hcap w hne)
    (fun hn=>False.elim (hn (Finset.mem_univ v)))

#print axioms actual_quiet_cap_patch_measurable
#print axioms actual_quiet_cap_patch_disjoint
#print axioms actual_quiet_area_exact_over_cap
end SAQG.Full.Gravity.ProductScreen
