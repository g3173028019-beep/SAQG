import Causal.Section12NativeFlatDefects
import Causal.ReferencePoleArithmetic
/-! Actual unequal tilted polar/equatorial wedge factors in every native
cell. The square root and normalization are from the registered action. -/
namespace SAQG.Causal.FacetTransport
noncomputable section
set_option maxHeartbeats 500000

def cellGap (d : NorthLengthVariation) (i : ClosedHingeIndex) (s : Bool×Fin 3) :=
  let G := registeredLocalProjected d (.inl i) s
  (G 0 1)^2 - G 0 0*G 1 1

theorem closed_wedge_area_volume {d : NorthLengthVariation} (C : ClosedBranchAt d)
    (B : ExteriorBranchAt d) (s : Bool×Fin 3) (i : ClosedHingeIndex)
    (I : (.inl i : AllRegisteredHinge)∈registeredCellHinges s) :
    closedArea d i*√(cellGap d i s)=√(-(registeredCellEdgeGram d s).det)/2 := by
  have P := registered_local_tangent_strict d (.inl i) s C B
  have R := geometric_registered_pair_volume_readback d C B s (.inl i) I
    (pickedHingePermutation s (.inl i)) (picked_hinge_permutation_reads s (.inl i) I)
  have H := registered_local_hinge_area_is_geometric d (.inl i) s P.le
  change _=closedArea d i at H
  rw [←H,R,Real.sqrt_mul P.le]
  unfold cellGap;ring

private theorem polar_wedge_mem (b : Bool) (k : Fin 3) :
    (.inl (.inl b) : AllRegisteredHinge)∈registeredCellHinges (!b,k) := by
  revert b k;decide

private theorem eq_wedge_mem (i : Fin 3) (a b : Bool) :
    (.inl (.inr i) : AllRegisteredHinge)∈registeredCellHinges (equatorialStarCell i a b) := by
  revert i a b;decide

theorem cellGap_polar {d : NorthLengthVariation} (C : ClosedBranchAt d) (b : Bool) (k : Fin 3) :
    cellGap d (.inl b) (!b,k)=polarGap d b k := by
  unfold cellGap polarGap polarCross polarRayU polarRayV
  simp only [registered_closed_local_projection_is_actual d C];rfl

theorem cellGap_eq {d : NorthLengthVariation} (C : ClosedBranchAt d) (k : Fin 3) (a b : Bool) :
    cellGap d (.inr k) (equatorialStarCell k a b)=eqGap d k a b := by
  unfold cellGap eqGap eqCross eqRaySq eqPoleSq
  simp only [registered_closed_local_projection_is_actual d C]
  fin_cases k <;> cases a <;> cases b <;> rfl

theorem actual_reference_volume_every_cell (s : Bool×Fin 3) :
    √(-(registeredCellEdgeGram 0 s).det)=√referenceCellVolumeSquare := by
  obtain ⟨u,k⟩ := s
  let b := !u
  have e : (!b)=u := by simp [b]
  have H := closed_wedge_area_volume actual_closed_reference_branch
    actual_exterior_branch_eventually_open.self_of_nhds (!b,k) (.inl b) (polar_wedge_mem b k)
  rw [cellGap_polar actual_closed_reference_branch,actual_polar_fixed_reference_gap,
    actual_reference_area_volume_factor,e] at H
  linarith

def lateralAreaNum (d : NorthLengthVariation) (i : ClosedHingeIndex) :=
  referenceVaried d .old (.shell (closedLink i))+referenceVaried d .new (.shell (closedLink i))-
    referenceVaried d .old .new

theorem actual_weighted_tilted_wedge {x y h b : ℝ} (W : x<y) (H : |h|<1)
    (C : ClosedBranchAt (lateralLineRegistration x y h b))
    (B : ExteriorBranchAt (lateralLineRegistration x y h b)) (s : Bool×Fin 3) (i : ClosedHingeIndex)
    (I : (.inl i : AllRegisteredHinge)∈registeredCellHinges s) :
    let d := lateralLineRegistration x y h b
    closedAreaPole d i*(-(1/√(cellGap d i s))) =
      -lateralAreaNum d i/(8*(y-x)*(1-lateralCellSign s*h)*√referenceCellVolumeSquare) := by
  dsimp only
  let d := lateralLineRegistration x y h b
  have T := closed_wedge_area_volume C B s i I
  rw [actual_lateral_cell_volume_scales b W H,actual_reference_volume_every_cell] at T
  have P := (actual_closed_area_positive d C i).ne'
  have J : 0<cellGap d i s := (registered_local_normal_strict d (.inl i) s I C B).2.2
  have G := (Real.sqrt_pos.mpr J).ne'
  have z : 8*(y-x)*(1-lateralCellSign s*h)*√referenceCellVolumeSquare =
      16*(closedArea d i*√(cellGap d i s)) := by dsimp [d];rw [T];ring
  rw [z]
  change lateralAreaNum d i/(16*closedArea d i)*(-(1/√(cellGap d i s)))=_
  field_simp [P,G];ring

theorem actual_weighted_polar_wedge {x y h b : ℝ} (W : x<y) (H : |h|<1)
    (C : ClosedBranchAt (lateralLineRegistration x y h b))
    (B : ExteriorBranchAt (lateralLineRegistration x y h b)) (p : Bool) (k : Fin 3) :
    let d := lateralLineRegistration x y h b
    closedAreaPole d (.inl p)*(-(1/√(polarGap d p k))) =
      -lateralAreaNum d (.inl p)/(8*(y-x)*(1-lateralCellSign (!p,k)*h)*√referenceCellVolumeSquare) := by
  simpa only [cellGap_polar C] using actual_weighted_tilted_wedge W H C B (!p,k) (.inl p) (polar_wedge_mem p k)

theorem actual_weighted_equatorial_wedge {x y h b : ℝ} (W : x<y) (H : |h|<1)
    (C : ClosedBranchAt (lateralLineRegistration x y h b))
    (B : ExteriorBranchAt (lateralLineRegistration x y h b)) (k : Fin 3) (a p : Bool) :
    let d := lateralLineRegistration x y h b
    closedAreaPole d (.inr k)*(-(1/√(eqGap d k a p))) =
      -lateralAreaNum d (.inr k)/(8*(y-x)*(1-lateralCellSign (equatorialStarCell k a p)*h)*√referenceCellVolumeSquare) := by
  simpa only [cellGap_eq C] using actual_weighted_tilted_wedge W H C B _ (.inr k) (eq_wedge_mem k a p)

#print axioms closed_wedge_area_volume
#print axioms cellGap_polar
#print axioms cellGap_eq
#print axioms actual_reference_volume_every_cell
#print axioms actual_weighted_tilted_wedge
#print axioms actual_weighted_polar_wedge
#print axioms actual_weighted_equatorial_wedge
end
end SAQG.Causal.FacetTransport
