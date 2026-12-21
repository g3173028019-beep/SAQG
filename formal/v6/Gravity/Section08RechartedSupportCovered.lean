import Gravity.Section08RechartedMeshImage
import Mathlib.Topology.MetricSpace.Contracting

/-! Actual compact test support is contained in the affine-recharted
mesh union if a collar is covered in the source and the local affine
mesh map is close to the true coordinate chart there. This is a
quantitative existence statement for a marked point, not only an
injectivity estimate on already moved simplices. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes
open scoped Topology NNReal
noncomputable section
set_option maxHeartbeats 1700000

theorem original_actual_near_identity_image_contains_ball
    (F : Coord→Coord) (x : Coord) (r : ℝ) (hr : 0≤r) (k : ℝ≥0) (hk : k<1)
    (residual : ∀ y∈closedBall x r,∀ z∈closedBall x r,
      dist (F y-y) (F z-z)≤(k:ℝ)*dist y z) :
    closedBall (F x) ((1-(k:ℝ))*r)⊆F '' closedBall x r := by
  intro w hw
  have ex : x∈closedBall x r := mem_closedBall_self hr
  let S := closedBall x r
  let : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  let : Nonempty S := ⟨⟨x,ex⟩⟩
  let T : S→S := fun y=>⟨(y:Coord)+w-F y,by
    rw [mem_closedBall,dist_eq_norm]
    have Q := residual y y.2 x ex
    rw [dist_eq_norm,dist_eq_norm] at Q
    have hy : ‖(y:Coord)-x‖≤r := (mem_closedBall_iff_norm.mp y.2)
    have hq : ‖w-F x‖≤(1-(k:ℝ))*r := mem_closedBall_iff_norm.mp hw
    rw [show (y:Coord)+w-F y-x=(w-F x)-((F y-y)-(F x-x)) by abel]
    apply (norm_sub_le _ _).trans
    have E := Q.trans (mul_le_mul_of_nonneg_left hy k.2)
    linarith only [E,hq]⟩
  have contract : ContractingWith k T := by
    refine ⟨hk,LipschitzWith.of_dist_le_mul ?_⟩
    intro y z
    change dist ((y:Coord)+w-F y) ((z:Coord)+w-F z)≤(k:ℝ)*dist (y:Coord) z
    have E : (y:Coord)+w-F y-((z:Coord)+w-F z)=-((F y-y)-(F z-z)) := by abel
    rw [dist_eq_norm,E,norm_neg,←dist_eq_norm]
    exact residual y y.2 z z.2
  let t := contract.fixedPoint T
  have Q : (t:Coord)+w-F t=t := congrArg Subtype.val contract.fixedPoint_isFixedPt
  refine ⟨t,t.2,?_⟩
  calc
    F t=F t+(((t:Coord)+w-F t)-t) := by rw [Q,sub_self,add_zero]
    _=w := by abel

theorem true_chart_test_support_covered_by_actual_affine_mesh
    {J : Type} (cells newCells : J→AffineCell)
    (F Ψ : Coord→Coord) (S : Set Coord) (r : ℝ) (hr : 0≤r) (k : ℝ≥0) (hk : k<1)
    (image : ∀ j,(newCells j).physicalSimplex=F '' (cells j).physicalSimplex)
    (cover : ∀ x∈S,closedBall x r⊆⋃ j,(cells j).physicalSimplex)
    (accuracy : ∀ x∈S,dist (Ψ x) (F x)≤(1-(k:ℝ))*r)
    (residual : ∀ x∈S,∀ y∈closedBall x r,∀ z∈closedBall x r,
      dist (F y-y) (F z-z)≤(k:ℝ)*dist y z) :
    Ψ '' S⊆⋃ j,(newCells j).physicalSimplex := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨q,hq,H⟩ := original_actual_near_identity_image_contains_ball F x r hr k hk (residual x hx)
    (mem_closedBall.mpr (accuracy x hx))
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (cover x hx hq)
  refine Set.mem_iUnion.mpr ⟨j,?_⟩
  rw [image j]
  exact ⟨q,hj,H⟩

#print axioms original_actual_near_identity_image_contains_ball
#print axioms true_chart_test_support_covered_by_actual_affine_mesh
end
end SAQG.Sections.Gravity.ReggeInterpolation
