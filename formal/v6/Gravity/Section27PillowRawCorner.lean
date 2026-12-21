import Gravity.Section27PillowPhysicalCover

/-! Original doubled rectangle representative-to-square readback.
This exposes the signed square of the actual native corner quotient,
rather than substituting an arbitrary chart. -/
namespace SAQG.Full.Gravity.ProductScreen
open Function Set Topology
noncomputable section
set_option maxHeartbeats 1000000

private theorem cutoffBounds :
    0≤resolvedCutoffSquare ∧ resolvedCutoffSquare≤(8:ℝ)^2 := by
  unfold resolvedCutoffSquare
  have N := concreteWeldRadius_increasing.monotone (show (0:ℝ)≤4 by norm_num)
  rw [concreteWeldRadius_interior 0 (by norm_num)] at N
  exact ⟨sq_nonneg _, pow_le_pow_left₀ N (concreteWeldRadius_outer_bound.trans (by norm_num)) 2⟩

private theorem insideDelta (w : Bool×Bool) (p : Rect 8 8) :
    0≤(rectangleToCorner w.1 w.2 p).1 ∧ 0≤(rectangleToCorner w.1 w.2 p).2 := by
  rcases w with ⟨a,b⟩
  have X := p.1.property
  have Y := p.2.property
  cases a <;> cases b <;>
    simp [rectangleToCorner,sheetSign] <;>
    constructor <;> linarith [X.1,X.2,Y.1,Y.2]

theorem actual_registered_old_chart_raw_corner (w : Bool×Bool) (s : Bool)
    (p : Rect 8 8) (B : cornerNormSq (rectangleToCorner w.1 w.2 p)≤resolvedCutoffSquare) :
    actual_cap_disk_weld ((actual_four_core_screen_chart w.1 w.2)
      ⟨Quotient.mk (rectangleSeam 8 8) (s,p),B⟩).val=
      rawCornerSquare s (rectangleToCorner w.1 w.2 p) := by
  rcases w with ⟨b₁,b₂⟩
  let quarter : QuarterDisc resolvedCutoffSquare :=
    ⟨rectangleToCorner b₁ b₂ p,(insideDelta (b₁,b₂) p).1,(insideDelta (b₁,b₂) p).2,B⟩
  let old := original_corner_patch_to_disk (a:=8) (b:=8) (R:=resolvedCutoffSquare)
    (by norm_num) (by norm_num) cutoffBounds.1 cutoffBounds.2 cutoffBounds.2 b₁ b₂
  let place := actualPlaceCorner (a:=8) (b:=8) (R:=resolvedCutoffSquare)
    (by norm_num) (by norm_num) cutoffBounds.2 cutoffBounds.2 b₁ b₂
  have X : place (Quotient.mk (cornerSeam resolvedCutoffSquare) (s,quarter))=
      (⟨Quotient.mk (rectangleSeam 8 8) (s,p),B⟩ : ResolvedCornerPatch b₁ b₂) := by
    apply Subtype.ext
    change Quotient.mk (rectangleSeam 8 8) (s,placeCornerPoint
      (by norm_num) (by norm_num) cutoffBounds.2 cutoffBounds.2 b₁ b₂ quarter)=_
    congr 2
    · apply Prod.ext <;> apply Subtype.ext
      · cases b₁ <;> norm_num [placeCornerPoint,quarter,rectangleToCorner,sheetSign]
      · cases b₂ <;> norm_num [placeCornerPoint,quarter,rectangleToCorner,sheetSign]
  have Y : (old (place (Quotient.mk (cornerSeam resolvedCutoffSquare) (s,quarter)))).val=
      rawCornerSquare s quarter.val := by
    let E := Equiv.ofBijective place
      (actualPlaceCorner_bijective (a:=8) (b:=8) (R:=resolvedCutoffSquare)
        (by norm_num) (by norm_num) cutoffBounds.2 cutoffBounds.2 b₁ b₂)
    change ((actual_folded_corner_disk_homeomorphism cutoffBounds.1)
      (E.symm (E (Quotient.mk (cornerSeam resolvedCutoffSquare) (s,quarter))))).val=_
    rw [Equiv.symm_apply_apply]
    rfl
  rw [X] at Y
  let C := actual_cap_disk_to_old_corner_homeomorphism
  have F : actual_four_core_screen_chart b₁ b₂ = old.trans C.symm := rfl
  rw [F]
  change (C (C.symm (old (⟨Quotient.mk (rectangleSeam 8 8) (s,p),B⟩ :
    ResolvedCornerPatch b₁ b₂)))).val=_
  exact (congrArg (fun q : CornerDisc resolvedCutoffSquare=>q.val)
    (C.apply_symm_apply (old ⟨Quotient.mk (rectangleSeam 8 8) (s,p),B⟩))).trans Y

#print axioms actual_registered_old_chart_raw_corner
end
end SAQG.Full.Gravity.ProductScreen

