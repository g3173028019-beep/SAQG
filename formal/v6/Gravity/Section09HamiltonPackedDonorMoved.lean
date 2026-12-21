import Gravity.Section09HamiltonPackedDonorLinear

/-! Periodization commutes with the actual degree-one axial movement.
Thus composition is on the published physical periodic array itself,
not on a surrogate sample or a theta/cover-mismatched field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter Metric
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

private theorem periodized_cover_composition_commutes {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ψ : TorusCover→TorusCover) (deck : ∀ x k,Ψ (x+torusLattice k)=Ψ x+torusLattice k)
    (f : TorusCover→V) (x : TorusCover) :
    periodize (fun y : ℝ×Coord=>f (Ψ y.2)) (0,x) =
      periodize (fun y : ℝ×Coord=>f y.2) (0,Ψ x) := by
  unfold periodize
  apply finsum_congr
  intro k
  have E := deck (x-latticeVector k) k
  change Ψ (x-latticeVector k + latticeVector k)=Ψ (x-latticeVector k)+latticeVector k at E
  rw [sub_add_cancel] at E
  exact congrArg f (eq_sub_of_add_eq E.symm)

private theorem periodize_slot
    (F : TorusCover→PackedSectionSlot→ℝ) (center : TorusCover) (r : ℝ)
    (small : r<1/2) (zero : ∀ x,x∉closedBall center r→F x=0) (x : TorusCover)
    (j : PackedSectionSlot) :
    periodize (fun y : ℝ×Coord=>F y.2) (0,x) j =
      periodize (fun y : ℝ×Coord=>F y.2 j) (0,x) := by
  have z : ∀ (_ : ℝ) y,y∉closedBall center r→F y j=0 :=
    fun _ y hy=>congrFun (zero y hy) j
  by_cases E : x∈translates center r
  · obtain ⟨k,hk⟩ := E
    rw [periodize_chart_readback _ small (fun _=>zero) 0 x k hk,
      periodize_chart_readback _ small z 0 x k hk]
  · rw [periodize_zero_exterior _ center r (fun _=>zero) 0 x E,
      periodize_zero_exterior _ center r z 0 x E]
    rfl

def packedMovedRouting :
    ((PackedSectionSlot→ℝ)×(PackedSectionSlot→ℝ))→ₗ[ℝ](PackedSectionSlot→ℝ) where
  toFun v
    | .inl (.inr i) => v.2 (.inl (.inr i))
    | .inl (.inl i) => v.1 (.inl (.inl i))
    | .inr i => v.1 (.inr i)
  map_add' a b := by
    funext j
    rcases j with ((i|i)|i) <;> rfl
  map_smul' a b := by
    funext j
    rcases j with ((i|i)|i) <;> rfl

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]

namespace ValidPackedDonor

def fixedRaw (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) :=
  periodizedNativeDonor id (D.W T k) (D.ξ T k)

private theorem localZero (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) (x : TorusCover)
    (out : x∉closedBall D.center (D.radius+D.slack)) :
    packedNativeDonorLocal D.Ψ (D.W T k) (D.ξ T k) x=0 ∧
    packedNativeDonorLocal id (D.W T k) (D.ξ T k) x=0 := by
  obtain ⟨A,B⟩ := original_localized_packed_donor_displacement_support D.θ D.wgt D.projection
    D.Ψ D.Φ D.left D.right D.center D.radius D.slack D.slackNonneg D.support D.moved x out
  classical
  have H y (hy : hNormalizedSite y ∉ transportedTargetSupport (hActualAxialMap D.Φ) D.wgt) :=
    D.valid.original_split_correction_zero_off_transported_support (hActualAxialMap D.Φ)
      D.smoothΦ.continuous D.dual D.wgt (actualNativeElevenMetric T k) (actualNativeElevenMark T k) hy
  have wa : D.W T k (hNormalizedSite x)=0 := (H x A).1.eq_of_nhds
  have xa : D.ξ T k (hNormalizedSite x)=0 := (H x A).2.eq_of_nhds
  have xb : D.ξ T k (hNormalizedSite (D.Ψ x))=0 := (H (D.Ψ x) B).2.eq_of_nhds
  constructor
  · change packedInteriorLinear x (D.W T k (hNormalizedSite x),D.ξ T k (hNormalizedSite (D.Ψ x)))=0
    rw [wa,xb]
    exact map_zero (packedInteriorLinear x)
  · change packedInteriorLinear x (D.W T k (hNormalizedSite x),D.ξ T k (hNormalizedSite x))=0
    rw [wa,xa]
    exact map_zero (packedInteriorLinear x)

theorem original_periodized_actual_donor_fixed_and_moved_split
    (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) (x : TorusCover)
    (deck : ∀ y j,D.Ψ (y+torusLattice j)=D.Ψ y+torusLattice j) :
    D.raw T k x=packedMovedRouting (D.fixedRaw T k x,D.fixedRaw T k (D.Ψ x)) := by
  funext j
  let f := packedNativeDonorLocal D.Ψ (D.W T k) (D.ξ T k)
  let g := packedNativeDonorLocal id (D.W T k) (D.ξ T k)
  have fs := periodize_slot f D.center (D.radius+D.slack) D.small (fun y hy=>(D.localZero T k y hy).1)
  have gs := periodize_slot g D.center (D.radius+D.slack) D.small (fun y hy=>(D.localZero T k y hy).2)
  rcases j with ((i | i) | i)
  · change periodize (fun y : ℝ×Coord=>f y.2) (0,x) (.inl (.inl i)) =
      periodize (fun y : ℝ×Coord=>g y.2) (0,x) (.inl (.inl i))
    rw [fs,gs]
    rfl
  · change periodize (fun y : ℝ×Coord=>f y.2) (0,x) (.inl (.inr i)) =
      periodize (fun y : ℝ×Coord=>g y.2) (0,D.Ψ x) (.inl (.inr i))
    rw [fs,gs]
    exact periodized_cover_composition_commutes D.Ψ deck
      (fun y=>packedAxialLinear (D.ξ T k (hNormalizedSite y)) i) x
  · change periodize (fun y : ℝ×Coord=>f y.2) (0,x) (.inr i) =
      periodize (fun y : ℝ×Coord=>g y.2) (0,x) (.inr i)
    rw [fs,gs]
    rfl

#print axioms original_periodized_actual_donor_fixed_and_moved_split
end ValidPackedDonor
end SAQG.Sections.Gravity.Hamilton09

