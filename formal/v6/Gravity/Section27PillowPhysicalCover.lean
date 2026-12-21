import Gravity.Section27PillowCapPatch

/-! Assemble the four disjoint actual cap reattachments. The corrected
map is the exact topological double cover and agrees on true exterior
and collar regions with the previously constructed flat map. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set Filter Function Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1100000

private theorem otherCapFixed (w v : Bool×Bool) (E : w≠v) (p : FourCoreScreen)
    (H : actual_corner_dist_sq 8 8 v.1 v.2 p≤resolvedCutoffSquare) :
    actualPillowOneCapHomeomorph w p=p := by
  have D : w.1≠v.1 ∨ w.2≠v.2 := by
    by_contra! F
    exact E (Prod.ext F.1 F.2)
  have X := actual_four_core_screen_charts_disjoint w.1 w.2 v.1 v.2 D
  have N : ¬actual_corner_dist_sq 8 8 w.1 w.2 p≤resolvedCutoffSquare :=
    fun T=>Set.disjoint_left.mp X T H
  exact actual_pillow_correct_one_cap_outside w p N

def actualPillowFourCapHomeomorph : FourCoreScreen ≃ₜ FourCoreScreen :=
  (((actualPillowOneCapHomeomorph (false,false)).trans
    (actualPillowOneCapHomeomorph (false,true))).trans
    (actualPillowOneCapHomeomorph (true,false))).trans
    (actualPillowOneCapHomeomorph (true,true))

theorem actual_pillow_four_cap_homeomorph_matches_each (v : Bool×Bool) (p : FourCoreScreen)
    (H : actual_corner_dist_sq 8 8 v.1 v.2 p≤resolvedCutoffSquare) :
    actualPillowFourCapHomeomorph p=actualPillowOneCapHomeomorph v p := by
  have T := actual_pillow_one_cap_retains_disk v p H
  rcases v with ⟨a,b⟩
  cases a <;> cases b
  · unfold actualPillowFourCapHomeomorph
    simp only [Homeomorph.trans_apply]
    rw [otherCapFixed (false,true) (false,false) (by decide) _ T,
      otherCapFixed (true,false) (false,false) (by decide) _ T,
      otherCapFixed (true,true) (false,false) (by decide) _ T]
  · unfold actualPillowFourCapHomeomorph
    simp only [Homeomorph.trans_apply]
    rw [otherCapFixed (false,false) (false,true) (by decide) _ H,
      otherCapFixed (true,false) (false,true) (by decide) _ T,
      otherCapFixed (true,true) (false,true) (by decide) _ T]
  · unfold actualPillowFourCapHomeomorph
    simp only [Homeomorph.trans_apply]
    rw [otherCapFixed (false,false) (true,false) (by decide) _ H,
      otherCapFixed (false,true) (true,false) (by decide) _ H,
      otherCapFixed (true,true) (true,false) (by decide) _ T]
  · unfold actualPillowFourCapHomeomorph
    simp only [Homeomorph.trans_apply]
    rw [otherCapFixed (false,false) (true,true) (by decide) _ H,
      otherCapFixed (false,true) (true,true) (by decide) _ H,
      otherCapFixed (true,false) (true,true) (by decide) _ H]

theorem actual_pillow_four_cap_homeomorph_identity_outer (p : FourCoreScreen)
    (H : ∀ v : Bool×Bool, (concreteWeldRadius 3)^2≤actual_corner_dist_sq 8 8 v.1 v.2 p) :
    actualPillowFourCapHomeomorph p=p := by
  unfold actualPillowFourCapHomeomorph
  simp only [Homeomorph.trans_apply]
  rw [actual_pillow_one_cap_identity (false,false) p (H _),
    actual_pillow_one_cap_identity (false,true) p (H _),
    actual_pillow_one_cap_identity (true,false) p (H _),
    actual_pillow_one_cap_identity (true,true) p (H _)]

def actualPillowPhysicalCover (p : UnitAddTorus (Fin 2)) : FourCoreScreen :=
  actualPillowFourCapHomeomorph (pillowFlatTorusCover p)

theorem actual_pillow_physical_cover_quotient : IsQuotientMap actualPillowPhysicalCover :=
  actualPillowFourCapHomeomorph.isQuotientMap.comp actual_pillow_flat_torus_quotient

theorem actual_pillow_physical_cover_fibres (p q : UnitAddTorus (Fin 2)) :
    actualPillowPhysicalCover p=actualPillowPhysicalCover q ↔ q=p ∨ q= -p :=
  (actualPillowFourCapHomeomorph.injective.eq_iff).trans
    (actual_pillow_flat_torus_exact_fibres p q)

theorem actual_pillow_physical_cover_cap_readback (w : Bool×Bool)
    (z : UnitAddTorus (Fin 2))
    (B : actual_corner_dist_sq 8 8 w.1 w.2 (pillowFlatTorusCover z)≤resolvedCutoffSquare) :
    ∃ q : ResolvedCornerPatch w.1 w.2,
      q.val=actualPillowPhysicalCover z ∧
      (((actual_four_core_screen_chart w.1 w.2) q).val)=
        actualPillowCapReparam (((actual_four_core_screen_chart w.1 w.2)
          ⟨pillowFlatTorusCover z,B⟩).val) := by
  obtain ⟨q,Q,E⟩ := actual_pillow_one_cap_chart_readback w (pillowFlatTorusCover z) B
  refine ⟨q,?_,E⟩
  unfold actualPillowPhysicalCover
  rw [actual_pillow_four_cap_homeomorph_matches_each w _ B]
  exact Q

#print axioms actual_pillow_four_cap_homeomorph_matches_each
#print axioms actual_pillow_four_cap_homeomorph_identity_outer
#print axioms actual_pillow_physical_cover_quotient
#print axioms actual_pillow_physical_cover_fibres
#print axioms actual_pillow_physical_cover_cap_readback
end
end SAQG.Full.Gravity.ProductScreen

