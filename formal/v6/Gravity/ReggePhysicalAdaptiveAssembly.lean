import Gravity.ReggePhysicalCellVolumeBound
import Gravity.ReggeRegisteredMaxHingeOwner
import Gravity.ReggeAdaptiveAggregation

/-! The adaptive weighting is applied to the true physical registry and
its actual global cells. The result replaces the global hinge-count
shortcut in §8.5 without requiring quasi-uniform mesh refinement. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set MeasureTheory AffineStar SimplexStokes SAQG.Gravity.ReggeAdaptiveAggregation
open scoped BigOperators Function
noncomputable section
set_option maxHeartbeats 1000000

variable {Q T E H : Type} [Fintype Q] [Fintype H] [DecidableEq Q]
variable {cell : Q→SpacelikeCell4}

def physicalAdaptiveCountConstant (C : ℝ) : ℝ := 20*(96*C^4/referenceCellVolume)

theorem physicalAdaptiveCountConstant_nonneg (C : ℝ) : 0≤physicalAdaptiveCountConstant C := by
  unfold physicalAdaptiveCountConstant
  have := referenceCellVolume_pos
  positivity

theorem MeshFaceIncidences.localHingeScale_four_le_owner_volume (D : PhysicalDevelopedRegistry T H)
    (M : MeshFaceIncidences Q T E cell D.A) (C : ℝ) (hC : 0≤C)
    (hshape : ∀ q,‖((cell q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C) (h : H) :
    (D.localHingeScale h)^4≤(96*C^4/referenceCellVolume)*
      (volume : Measure Coord).real (cell (M.maxHingeOwner D h)).S.physicalSimplex := by
  rw [←M.maxHingeOwner_scale D]
  exact (cell _).S.scale_four_le_volume (cell _).size_pos C hC (hshape _)

theorem physical_registered_adaptive_four_five (D : PhysicalDevelopedRegistry T H)
    (M : MeshFaceIncidences Q T E cell D.A)
    (disjoint : Pairwise (Disjoint on fun q => interior (cell q).S.physicalSimplex))
    (a C : ℝ) (ha : 0≤a) (hC : 0≤C)
    (hscale : ∀ q,(cell q).S.h≤a)
    (hshape : ∀ q,‖((cell q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    let volumeTotal := (volume : Measure Coord).real (⋃ q,(cell q).S.physicalSimplex)
    (∑ h : H,(D.localHingeScale h)^4)≤physicalAdaptiveCountConstant C*volumeTotal ∧
    (∑ h : H,(D.localHingeScale h)^5)≤a*(physicalAdaptiveCountConstant C*volumeTotal) := by
  let V := fun q => (volume : Measure Coord).real (cell q).S.physicalSimplex
  let c := 96*C^4/referenceCellVolume
  have hc : 0≤c := by have := referenceCellVolume_pos; dsimp [c]; positivity
  have hV (q : Q) : 0≤V q := ENNReal.toReal_nonneg
  have h := adaptive_four_five (M.maxHingeOwner D) D.localHingeScale V 20 c a hc ha
    (fun h => (D.localHingeScale_pos h).le) (M.localHingeScale_le_global_max D a hscale) hV
    (M.localHingeScale_four_le_owner_volume D C hC hshape) (M.owner_fiber_card_le_twenty D)
  have hsum : (∑ q : Q,V q)=(volume : Measure Coord).real (⋃ q,(cell q).S.physicalSimplex) :=
    physical_cell_sum_real_volume (fun q => (cell q).S) disjoint
  simpa only [hsum,c,physicalAdaptiveCountConstant,Nat.cast_ofNat] using h

theorem physical_registered_adaptive_weighted_error (D : PhysicalDevelopedRegistry T H)
    (M : MeshFaceIncidences Q T E cell D.A)
    (disjoint : Pairwise (Disjoint on fun q => interior (cell q).S.physicalSimplex))
    (C B r : ℝ) (hC : 0≤C) (hB : 0≤B)
    (hshape : ∀ q,‖((cell q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (err : H→ℝ) (hLocal : ∀ h,|err h|≤(B*r^2)*(D.localHingeScale h)^4) :
    |∑ h : H,err h|≤(B*r^2)*(physicalAdaptiveCountConstant C*
      (volume : Measure Coord).real (⋃ q,(cell q).S.physicalSimplex)) := by
  let V := fun q => (volume : Measure Coord).real (cell q).S.physicalSimplex
  let c := 96*C^4/referenceCellVolume
  have hc : 0≤c := by have := referenceCellVolume_pos; dsimp [c]; positivity
  have hV (q : Q) : 0≤V q := ENNReal.toReal_nonneg
  have hh := adaptive_weighted_error (M.maxHingeOwner D) D.localHingeScale err V 20 c B r hc hB hV
    (M.localHingeScale_four_le_owner_volume D C hC hshape) (M.owner_fiber_card_le_twenty D) hLocal
  have hsum : (∑ q : Q,V q)=(volume : Measure Coord).real (⋃ q,(cell q).S.physicalSimplex) :=
    physical_cell_sum_real_volume (fun q => (cell q).S) disjoint
  simpa only [hsum,c,physicalAdaptiveCountConstant,Nat.cast_ofNat] using hh

end
end SAQG.Sections.Gravity.ReggeInterpolation
