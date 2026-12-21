import Gravity.Section09MovingTargetCutoff
import Section09PhysicalMaskedFieldGlue

/-! A native representative of each actual atlas target weight. It is
compactly supported in one original chart; its literal periodization is
the actual normalized partition, including the exterior complement. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9

variable {I : Type*} (O : I→Set Coord) {J : Set Coord}

def originalNativeTargetWeight (A : FiniteNativeMaskAtlas O J) (C : NativeMaskChart O) (x : Coord) : ℝ :=
  C.bump x / atlasDenom O A x

theorem original_native_target_weight_smooth (A : FiniteNativeMaskAtlas O J) (C : NativeMaskChart O) :
    ContDiff ℝ ∞ (originalNativeTargetWeight O A C) :=
  C.bump.contDiff.div (atlasDenom_smooth O A) (fun x=>(atlasDenom_pos O A x).ne')

theorem original_native_target_weight_closed_support (A : FiniteNativeMaskAtlas O J) (C : NativeMaskChart O) :
    tsupport (originalNativeTargetWeight O A C) ⊆ closedBall C.center C.bump.rOut := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  apply ball_subset_closedBall
  rw [←C.bump.support_eq]
  by_contra H
  exact (Function.mem_support.mp hx) (by simp [originalNativeTargetWeight,Function.notMem_support.mp H])

theorem original_native_target_weight_periodizes_exactly (A : FiniteNativeMaskAtlas O J)
    (C : NativeMaskChart O) (p : ℝ) (x : Coord) :
    periodize (fun y : ℝ×Coord=>originalNativeTargetWeight O A C y.2) (p,x)=atlasWeight O A C x := by
  let F := fun y : ℝ×Coord=>originalNativeTargetWeight O A C y.2
  have zero (p : ℝ) (y : Coord) (hy : y∉closedBall C.center C.bump.rOut) : F (p,y)=0 :=
    Function.notMem_support.mp (fun h=>hy (original_native_target_weight_closed_support O A C
      (subset_tsupport _ h)))
  by_cases W : x∈translates C.center C.bump.rOut
  · obtain ⟨k,hk⟩ := W
    rw [periodize_chart_readback F C.small zero p x k hk]
    unfold F originalNativeTargetWeight atlasWeight
    rw [periodicBump_readback O C x k hk]
    have E := atlasDenom_periodic O A k (x-latticeVector k)
    rw [sub_add_cancel] at E
    rw [E]
  · rw [periodize_zero_exterior F _ _ zero p x W]
    simp [atlasWeight,periodicBump_zero O C x W]

theorem original_native_target_split_partition (A : FiniteNativeMaskAtlas O J)
    (p : ℝ) (x : Coord) (hx : x∈⋃ C∈A.charts,C.inner O) :
    (∑ C∈A.charts,periodize (fun y : ℝ×Coord=>originalNativeTargetWeight O A C y.2) (p,x))=1 := by
  classical
  simp only [original_native_target_weight_periodizes_exactly O A _ p x]
  exact (atlas_no_exterior_on_inner_cover O A x hx).2

theorem original_transported_native_target_weight_in_collar (A : FiniteNativeMaskAtlas O J)
    (C : NativeMaskChart O) (Φ ψ : Coord→Coord)
    (inverse : ∀ x, ψ (Φ x)=x) (U : Set Coord)
    (near : closedBall C.center C.bump.rOut⊆U)
    (nearMoved : ψ '' closedBall C.center C.bump.rOut⊆U) :
    transportedTargetSupport Φ (originalNativeTargetWeight O A C)⊆U := by
  intro x hx
  rcases hx with h|h
  · exact nearMoved ⟨Φ x,original_native_target_weight_closed_support O A C h,inverse x⟩
  · exact near (original_native_target_weight_closed_support O A C h)

#print axioms original_native_target_weight_periodizes_exactly
#print axioms original_native_target_split_partition
#print axioms original_transported_native_target_weight_in_collar
end SAQG.Sections.Gravity.Smooth9.RingMask
