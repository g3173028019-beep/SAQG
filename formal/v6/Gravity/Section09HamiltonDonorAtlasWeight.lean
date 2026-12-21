import Gravity.Section09HamiltonPackedDonorGlobalSlope
import Gravity.Section09MovingTargetAtlas

/-! The fixed atlas weight used in the tame right-inverse is the same
periodic section as the true transverse target fed to the physical donor.
Only the transverse bump value at the physical slice enters this identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

theorem physicalTargetWeight_eq_of_value_eq {a b : PhysicalTargetWeight}
    (eq : a.value=b.value) : a=b := by
  cases a
  cases b
  cases eq
  rfl

variable {ι : Type*} {K : Set Coord}

/-- The genuine normalized atlas partition as a full smooth periodic weight. -/
def atlasPhysicalTargetWeight
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (C : NativeMaskChart O) :
    PhysicalTargetWeight where
  value := atlasWeight O N C
  smooth := atlasWeight_smooth O N C
  periodic := fun q k=>(atlasWeights_periodic O N k q).1 C

@[simp] theorem atlasPhysicalTargetWeight_value
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (C : NativeMaskChart O) :
    (atlasPhysicalTargetWeight O N C).value=atlasWeight O N C := rfl

namespace ValidPackedDonor

theorem original_periodic_donor_weight_depends_only_on_native_weight
    (D D' : ValidPackedDonor)
    (same : ∀ q,D.wgt (hNormalizedSite q)=D'.wgt (hNormalizedSite q)) :
    D.originalPeriodicDonorWeight=D'.originalPeriodicDonorWeight := by
  apply physicalTargetWeight_eq_of_value_eq
  have H : (fun z : ℝ×TorusCover=>D.wgt (hNormalizedSite z.2)) =
      (fun z : ℝ×TorusCover=>D'.wgt (hNormalizedSite z.2)) := funext (fun z=>same z.2)
  funext q
  change periodize (fun z : ℝ×TorusCover=>D.wgt (hNormalizedSite z.2)) (0,q)=
    periodize (fun z : ℝ×TorusCover=>D'.wgt (hNormalizedSite z.2)) (0,q)
  rw [H]

theorem original_donor_weight_is_exact_atlas_of_native_slice
    (D : ValidPackedDonor)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (C : NativeMaskChart O)
    (same : ∀ q,D.wgt (hNormalizedSite q)=originalNativeTargetWeight O N C q) :
    D.originalPeriodicDonorWeight=atlasPhysicalTargetWeight O N C := by
  apply physicalTargetWeight_eq_of_value_eq
  have H : (fun z : ℝ×TorusCover=>D.wgt (hNormalizedSite z.2)) =
      (fun z : ℝ×TorusCover=>originalNativeTargetWeight O N C z.2) :=
    funext (fun z=>same z.2)
  funext q
  change periodize (fun z : ℝ×TorusCover=>D.wgt (hNormalizedSite z.2)) (0,q)=atlasWeight O N C q
  rw [H,original_native_target_weight_periodizes_exactly]

theorem original_transverse_donor_weight_is_exact_atlas
    (D : ValidPackedDonor)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (C : NativeMaskChart O)
    (b : ContDiffBump (0:FieldOffsets))
    (literal : ∀ q,D.wgt q=originalNativeTargetWeight O N C (cover spacetimeChart q)*b q.2) :
    D.originalPeriodicDonorWeight=atlasPhysicalTargetWeight O N C := by
  apply D.original_donor_weight_is_exact_atlas_of_native_slice O N C
  intro q
  have hb : b (0:FieldOffsets)=1 := b.one_of_mem_closedBall
    (Metric.mem_closedBall_self b.rIn_pos.le)
  rw [literal]
  change originalNativeTargetWeight O N C (spacetimeChart (spacetimeChart.symm q))*b 0=
    originalNativeTargetWeight O N C q
  rw [spacetimeChart.apply_symm_apply,hb,mul_one]

end ValidPackedDonor

#print axioms physicalTargetWeight_eq_of_value_eq
#print axioms atlasPhysicalTargetWeight_value
#print axioms ValidPackedDonor.original_periodic_donor_weight_depends_only_on_native_weight
#print axioms ValidPackedDonor.original_donor_weight_is_exact_atlas_of_native_slice
#print axioms ValidPackedDonor.original_transverse_donor_weight_is_exact_atlas
end SAQG.Sections.Gravity.Hamilton09
