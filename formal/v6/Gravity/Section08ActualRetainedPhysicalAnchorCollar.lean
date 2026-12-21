import Gravity.Section08ActualPartialLinearCollarScale
import Gravity.Section08ActualRetainedHingeResponse

/-! The nonlinear image of the same original hinge sample is controlled
against each same-vertex affine cell. The correct collar has genuine
O(a_h) radius and contains the entire cell ball; it is not an assertion
that the nonlinear sample equals an affine barycentric image. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Metric AffineStar SimplexStokes
noncomputable section
set_option maxHeartbeats 3450000
set_option synthInstance.maxSize 640

theorem actual_recharted_true_sample_base_and_ball_collar (S T : AffineCell)
    (Ξ : Coord→Coord) (x : Coord) (a B : ℝ) (hb : 0<B)
    (scale : T.h=B*S.h) (s : S.h≤a)
    (atBase : T.base=Ξ S.base) (hx : x∈S.physicalSimplex)
    (lip : ‖Ξ S.base-Ξ x‖≤2*‖S.base-x‖) :
    ‖T.base-Ξ x‖≤2*a ∧ closedBall T.base T.h⊆closedBall (Ξ x) ((B+2)*a) := by
  have H : x∈closedBall S.base S.h :=
    S.simplex_subset_ball (S.physicalSimplex_eq_registeredHull ▸ hx)
  have N : ‖S.base-x‖≤S.h := by rw [norm_sub_rev]; exact mem_closedBall_iff_norm.mp H
  have e : ‖T.base-Ξ x‖≤2*a := by
    rw [atBase]
    exact lip.trans (mul_le_mul_of_nonneg_left (N.trans s) (by norm_num))
  refine ⟨e,?_⟩
  intro y hy
  rw [mem_closedBall_iff_norm,show y-Ξ x=(y-T.base)+(T.base-Ξ x) by abel]
  exact ((norm_add_le _ _).trans (add_le_add ((mem_closedBall_iff_norm.mp hy).trans
    (scale ▸ mul_le_mul_of_nonneg_left s hb.le)) e)).trans_eq (by ring)

theorem actual_recharted_collar_fits_normal_ball (x : Coord) (C a r : ℝ)
    (hx : ‖x‖≤r/4) (small : C*a≤r/4) :
    closedBall x (C*a)⊆closedBall (0:Coord) (r/2) := by
  intro y hy
  rw [mem_closedBall_iff_norm,sub_zero,show y=(y-x)+x by abel]
  exact ((norm_add_le _ _).trans (add_le_add ((mem_closedBall_iff_norm.mp hy).trans small) hx)).trans_eq (by ring)

theorem actual_indexed_collar_data_from_explicit_cell_anchor
    {I : Type} {F : PhysicalNormalPlane} (X : I→PlaneIncidence F)
    (x : Coord) (a C M N Λ : ℝ) (ha : 0≤a) (hC : 0≤C) (hM : 0≤M) (hN : 0≤N) (hΛ : 0≤Λ)
    (sizes : ∀ i,(X i).A.future.h≤a ∧ (X i).A.past.h≤a)
    (shape : ∀ i,‖((X i).A.future.frame.symm : Coord→L[ℝ]Coord)‖≤C ∧
      ‖((X i).A.past.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (anchor : ∀ i,‖(X i).A.future.base-x‖≤Λ*a ∧ ‖(X i).A.past.base-x‖≤Λ*a)
    (normal : ∀ i,‖(X i).A.normal‖≤M) (conormal : ∀ i,‖(X i).conormal‖≤N) :
    ActualIndexedLocalHingeCollarScale X x (closedBall x ((Λ+1)*a)) a C M N Λ := by
  have hball (S : AffineCell) (sz : S.h≤a) (sx : ‖S.base-x‖≤Λ*a) :
      closedBall S.base S.h⊆closedBall x ((Λ+1)*a) := by
    intro y hy
    rw [mem_closedBall_iff_norm,show y-x=(y-S.base)+(S.base-x) by abel]
    exact ((norm_add_le _ _).trans (add_le_add ((mem_closedBall_iff_norm.mp hy).trans sz) sx)).trans_eq (by ring)
  exact ⟨ha,hC,hM,hN,sizes,shape,mem_closedBall_self (by positivity),hΛ,anchor,
    fun i=>⟨hball _ (sizes i).1 (anchor i).1,hball _ (sizes i).2 (anchor i).2⟩,normal,conormal⟩

#print axioms actual_recharted_true_sample_base_and_ball_collar
#print axioms actual_recharted_collar_fits_normal_ball
#print axioms actual_indexed_collar_data_from_explicit_cell_anchor
end
end SAQG.Sections.Gravity.ReggeInterpolation
