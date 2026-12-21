import Gravity.Section08ActualRetainedPhysicalAnchorCollar
import Gravity.Section08ActualPartialRestPopulation
import Gravity.Section08ActualNormalizedLocalData

/-! True original hinge sample and actual affine after/before cells
share one physical small star collar. Reads from the same retained
incidence registry, not from independently chosen charts per edge. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP SimplexStokes
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 710

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {n : ℕ}

theorem ActualOrientedLocalMesh.actual_active_sample_and_straight_collar
    (G : PhysicalGeodesicHistory R) (time : ℝ) (center : Coord) (J : Coord≃L[ℝ]Coord)
    (m D r τ : ℝ) (N : ActualNormalizedLocalFields G time center J m D r τ)
    (hr : 0<r)
    (P : ActualOrientedLocalMesh R n (originalCellInCollar R n center (r/8)) N.Ξ)
    (h : H n) (ret : OriginalFullStarRetained R n (originalCellInCollar R n center (r/8)) h)
    (z : ∀ n,H n→Ref 2) (hz : z n h∈solid 2)
    (B C M N₁ : ℝ) (hb : 0<B) (C0 : 0≤C) (M0 : 0≤M) (N0 : 0≤N₁)
    (scale : ∀ q,(P.cellPath q 1).S.h=B*(R.cell n q.1).S.h)
    (shape : ∀ q,‖((P.cellPath q 1).S.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (normal : ∀ i,‖(P.rechartedIncidence h ret i).A.normal‖≤M)
    (conormal : ∀ i,‖(P.rechartedIncidence h ret i).conormal‖≤N₁) :
    let a := B*(R.registry n).localHingeScale h
    let x := N.Ξ (R.hingeSample z n h)
    let X := P.rechartedIncidence h ret
    let patch := closedBall x ((2/B+1)*a)
    (‖x‖≤r/4) ∧ (∀ i,(X i).after.h≤a) ∧
    ActualIndexedLocalHingeCollarScale X x patch a C M N₁ (2/B) ∧
    (∀ i j k t,t∈Icc (0:ℝ) 1→(X i).after.along j k t∈patch) := by
  intro a x X patch
  let D₀ := R.registry n
  let a₀ := D₀.localHingeScale h
  let old := D₀.indexedIncidence h
  let w := R.hingeSample z n h
  let rot := finRotate (D₀.walk h).length
  let one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hpos : 0<a₀ := D₀.localHingeScale_pos h
  have aa : 0≤a := (mul_pos hb hpos).le
  have member (i : Fin (D₀.walk h).length) : w∈(old i).after.physicalSimplex := by
    exact (old i).triangle_in_after_simplex (z n h) hz
  have er (i : Fin (D₀.walk h).length) : w∈ball center (r/8) := by
    let q := originalActiveIncidenceAfterCarrier h ret i
    have e := original_active_incidence_after_source h ret i
    apply q.2
    apply (R.cell n q.1).S.simplex_subset_ball
    rw [e]
    exact (old i).after.physicalSimplex_eq_registeredHull ▸ member i
  have Jr : ‖x‖≤r/4 := by
    have H := er (D₀.headIndex h)
    have H' : ‖w-center‖<r/8 := by simpa only [mem_ball,dist_eq_norm] using H
    have E := N.anchor w (ball_subset_closedBall (ball_subset_ball (by linarith only [hr]) H))
    exact E.trans (by linarith only [H'])
  have base (i : Fin (D₀.walk h).length) : (X i).after.base=N.Ξ (old i).after.base := by
    have e := P.recharted_incidence_after_vertices h ret i none
    simpa [AffineCell.vertex,refVertex] using e
  have data (i : Fin (D₀.walk h).length) :
      (X i).after.h≤a ∧ ‖((X i).after.frame.symm : Coord→L[ℝ]Coord)‖≤C ∧
      ‖(X i).after.base-x‖≤(2/B)*a := by
    let q := originalActiveIncidenceAfterCarrier h ret i
    have equal := P.original_active_incidence_after_chart h ret i
    have orig := original_active_incidence_after_source h ret i
    have le : (old i).after.h≤a₀ := D₀.indexedAfter_size_le_hingeScale h i
    have s : (X i).after.h=B*(old i).after.h := by
      change (P.rechartedIncidence h ret i).after.h=B*((D₀.indexedIncidence h i).after.h)
      rw [equal,scale,orig]
    have baseIn : (old i).after.base∈closedBall center (r/4) := by
      have HH : (old i).after.base∈ball center (r/8) := q.2 (by rw [orig]; exact mem_closedBall_self (old i).after.h_nonneg)
      exact ball_subset_closedBall (ball_subset_ball (by linarith only [hr]) HH)
    have lip := N.lip (old i).after.base baseIn w
      (ball_subset_closedBall (ball_subset_ball (by linarith only [hr]) (er i)))
    obtain ⟨L,_⟩ := actual_recharted_true_sample_base_and_ball_collar (old i).after (X i).after N.Ξ w a₀ B hb s le (base i) (member i) lip
    have cc : ‖((X i).after.frame.symm : Coord→L[ℝ]Coord)‖≤C := by
      change ‖((P.rechartedIncidence h ret i).after.frame.symm : Coord→L[ℝ]Coord)‖≤C
      rw [equal]
      exact shape q
    refine ⟨s ▸ mul_le_mul_of_nonneg_left le hb.le,cc,L.trans_eq ?_⟩
    unfold a
    change 2*a₀=(2/B)*(B*a₀)
    rw [←mul_assoc,div_mul_cancel₀ _ hb.ne']
  have bEq (i : Fin (D₀.walk h).length) : (X i).before=(X (rot.symm i)).after := by
    have E := P.original_active_star_closed R n h ret one (rot.symm i)
    change (X (rot.symm i)).after=(X (rot (rot.symm i))).before at E
    rw [Equiv.apply_symm_apply] at E
    exact E.symm
  let Pred := fun T : AffineCell=>T.h≤a ∧ ‖(T.frame.symm : Coord→L[ℝ]Coord)‖≤C ∧ ‖T.base-x‖≤(2/B)*a
  have both (i : Fin (D₀.walk h).length) : Pred (X i).A.future ∧ Pred (X i).A.past := by
    have A : Pred (X i).after := data i
    have B' : Pred (X i).before := (bEq i).symm ▸ data (rot.symm i)
    cases hS : (X i).side with
    | left => exact ⟨by simpa only [PlaneIncidence.after,hS] using A,by simpa only [PlaneIncidence.before,hS] using B'⟩
    | right => exact ⟨by simpa only [PlaneIncidence.before,hS] using B',by simpa only [PlaneIncidence.after,hS] using A⟩
  have C := actual_indexed_collar_data_from_explicit_cell_anchor X x a C M N₁ (2/B) aa C0 M0 N0
    (by positivity) (fun i=>⟨(both i).1.1,(both i).2.1⟩)
    (fun i=>⟨(both i).1.2.1,(both i).2.2.1⟩) (fun i=>⟨(both i).1.2.2,(both i).2.2.2⟩) normal conormal
  refine ⟨Jr,fun i=>(data i).1,C,?_⟩
  intro i j k s hs
  have H : (X i).after.along j k s∈closedBall (X i).after.base (X i).after.h :=
    mem_closedBall_iff_norm.mpr ((X i).after.along_bound j k hs)
  have E := C.ball_in_patch i
  cases hS : (X i).side with
  | left => simpa only [PlaneIncidence.after,hS] using E.1 (by simpa only [PlaneIncidence.after,hS] using H)
  | right => simpa only [PlaneIncidence.after,hS] using E.2 (by simpa only [PlaneIncidence.after,hS] using H)

#print axioms ActualOrientedLocalMesh.actual_active_sample_and_straight_collar
end
end SAQG.Sections.Gravity.ReggeInterpolation
