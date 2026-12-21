import Section09PhysicalRingAtlas
import Mathlib.Topology.MetricSpace.Thickening

/-! §9 2827–2836. Weighted local fields, genuinely smooth at the
exterior, and exact agreement (including germs) with one physical
field where its active chart reads agree. Also choose a single
moved-site collar width for all closed mask supports. -/
open Set Filter Metric Function Finset
open scoped ContDiff BigOperators Topology
namespace SAQG.Sections.Gravity.Smooth9
namespace RingMask

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option linter.unusedSectionVars false

variable {ι : Type*} (O : ι → Set Coord) {K : Set Coord}

theorem closed_mask_support_inside_own_translates (A : FiniteNativeMaskAtlas O K)
    (C : NativeMaskChart O) :
    tsupport (atlasWeight O A C) ⊆ translates C.center C.bump.rOut := by
  apply closure_minimal _ (translates_isClosed _ _)
  intro x hx
  by_contra H
  exact hx (by simp [atlasWeight,periodicBump_zero O C x H])

/-- On the closed support, not just at positive weights, the base and
a sufficiently small transformed site have a single native collar
with the same lattice choice. -/
theorem native_masks_common_moved_site_width (A : FiniteNativeMaskAtlas O K)
    (o : ∀ i, IsOpen (O i)) :
    ∃ r > 0, ∀ C∈A.charts, ∀ x∈tsupport (atlasWeight O A C), ∀ y,
      dist y x<r →
      ∃ k : Lattice, x - latticeVector k ∈ closedBall C.center C.bump.rOut ∧
        x - latticeVector k ∈ O C.nativeIndex ∧ y - latticeVector k ∈ O C.nativeIndex := by
  classical
  let P := fun (r : ℝ) (C : NativeMaskChart O) =>
    thickening r (closedBall C.center C.bump.rOut) ⊆ O C.nativeIndex
  have one (C : NativeMaskChart O) : ∃ r>0, P r C :=
    isCompact_closedBall _ _ |>.exists_thickening_subset_open (o _) C.closed_in_native
  have many (s : Finset (NativeMaskChart O)) : ∃ r>0, ∀ C∈s, P r C := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | insert C s _ ih =>
      obtain ⟨r,rp,rr⟩ := one C
      obtain ⟨q,qp,qq⟩ := ih
      refine ⟨min r q,lt_min rp qp,?_⟩
      intro B hB
      rcases Finset.mem_insert.mp hB with h|h
      · subst B
        exact (thickening_mono (min_le_left _ _) _).trans rr
      · exact (thickening_mono (min_le_right _ _) _).trans (qq B h)
  obtain ⟨r,r0,sub⟩ := many A.charts
  refine ⟨r,r0,?_⟩
  intro C hC x hx y hy
  obtain ⟨k,hk⟩ := closed_mask_support_inside_own_translates O A C hx
  refine ⟨k,hk,C.closed_in_native hk,sub C hC (mem_thickening_iff.mpr ⟨_,hk,?_⟩)⟩
  simpa only [dist_sub_right] using hy

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def chartNumerator (C : NativeMaskChart O) (F : ι → P×Coord→V) : P×Coord→V :=
  periodize (fun x : P×Coord => C.bump x.2 • F C.nativeIndex x)

def chartContribution (A : FiniteNativeMaskAtlas O K) (C : NativeMaskChart O)
    (F : ι → P×Coord→V) (x : P×Coord) : V :=
  (atlasDenom O A x.2)⁻¹ • chartNumerator O C F x

def blendedNativeField (A : FiniteNativeMaskAtlas O K) (F : ι → P×Coord→V) (E : P×Coord→V)
    (x : P×Coord) : V :=
  (∑ C ∈ A.charts, chartContribution O A C F x) + exteriorWeight O A x.2 • E x

theorem chart_contribution_zero (A : FiniteNativeMaskAtlas O K) (C : NativeMaskChart O)
    (F : ι → P×Coord→V) (p : P) (x : Coord)
    (out : x ∉ translates C.center C.bump.rOut) :
    chartContribution O A C F (p,x)=0 := by
  have z : ∀ (a : P) (y : Coord), y ∉ closedBall C.center C.bump.rOut →
      (fun q : P×Coord => C.bump q.2 • F C.nativeIndex q) (a,y)=0 := by
    intro a y hy
    have hb : C.bump y=0 := by
      by_contra H
      exact hy (ball_subset_closedBall (by rwa [← C.bump.support_eq]))
    simp [hb]
  unfold chartContribution chartNumerator
  rw [periodize_zero_exterior (fun q : P×Coord => C.bump q.2 • F C.nativeIndex q)
    C.center C.bump.rOut z p x out,smul_zero]

theorem chart_contribution_literal (A : FiniteNativeMaskAtlas O K) (C : NativeMaskChart O)
    (F : ι → P×Coord→V) (p : P) (x : Coord) (k : Lattice)
    (inChart : x-latticeVector k ∈ closedBall C.center C.bump.rOut) :
    chartContribution O A C F (p,x)=atlasWeight O A C x • F C.nativeIndex (p,x-latticeVector k) := by
  have z : ∀ (a : P) (y : Coord), y ∉ closedBall C.center C.bump.rOut →
      (fun q : P×Coord => C.bump q.2 • F C.nativeIndex q) (a,y)=0 := by
    intro a y hy
    have hb : C.bump y=0 := by
      by_contra H
      exact hy (ball_subset_closedBall (by rwa [← C.bump.support_eq]))
    simp [hb]
  unfold chartContribution chartNumerator atlasWeight
  rw [periodize_chart_readback _ C.small z p x k inChart,periodicBump_readback O C x k inChart]
  simp only [smul_smul,div_eq_mul_inv]
  rw [mul_comm]

/-- Arbitrary definitions of the local field outside its physical
chart do not affect the blend or its regularity. -/
theorem physical_masked_blend_smooth_and_periodic (o : ∀ i, IsOpen (O i))
    (A : FiniteNativeMaskAtlas O K) (F : ι → P×Coord→V) (E : P×Coord→V)
    (localSmooth : ∀ i, ContDiffOn ℝ ∞ (F i) (Prod.snd ⁻¹' O i))
    (extSmooth : ContDiff ℝ ∞ E)
    (extPeriodic : ∀ j p x, E (p,x+latticeVector j)=E (p,x)) :
    ContDiff ℝ ∞ (blendedNativeField O A F E) ∧
      (∀ j p x, blendedNativeField O A F E (p,x+latticeVector j)=blendedNativeField O A F E (p,x)) := by
  have nh (C : NativeMaskChart O) : ContDiff ℝ ∞ (chartNumerator O C F) :=
    (periodized_masked_local_field (F C.nativeIndex) C.bump C.small
      (Prod.snd ⁻¹' O C.nativeIndex) ((o _).preimage continuous_snd)
      (fun _ _ h => C.closed_in_native h) (localSmooth _)).1
  have sm (C : NativeMaskChart O) : ContDiff ℝ ∞ (chartContribution O A C F) :=
    (((atlasDenom_smooth O A).inv (fun x => (atlasDenom_pos O A x).ne')).comp
      contDiff_snd).smul (nh C)
  constructor
  · exact (ContDiff.sum fun C _ => sm C).add
      (((exteriorWeight_smooth O A).comp contDiff_snd).smul extSmooth)
  · intro j p x
    have per := (atlasWeights_periodic O A j x).2
    simp only [blendedNativeField,chartContribution,chartNumerator,atlasDenom_periodic,
      periodize_periodic,per,extPeriodic]

/-- All branches use the same reference on active masks. This is a
gluing conclusion, not a comparison of independently chosen fields. -/
theorem actual_masked_field_readback (A : FiniteNativeMaskAtlas O K) (F : ι → P×Coord→V)
    (E X : P×Coord→V) (p : P) (x : Coord)
    (inner : x ∈ ⋃ C ∈ A.charts, C.inner O)
    (read : ∀ C ∈ A.charts, ∀ k : Lattice, x-latticeVector k∈closedBall C.center C.bump.rOut →
      atlasWeight O A C x≠0 → F C.nativeIndex (p,x-latticeVector k) = X (p,x)) :
    blendedNativeField O A F E (p,x) = X (p,x) := by
  classical
  obtain ⟨ext,partition⟩ := atlas_no_exterior_on_inner_cover O A x inner
  have pair (C : NativeMaskChart O) (hC : C ∈ A.charts) :
      chartContribution O A C F (p,x) = atlasWeight O A C x • X (p,x) := by
    by_cases U : x ∈ translates C.center C.bump.rOut
    · obtain ⟨k,hk⟩ := U
      rw [chart_contribution_literal O A C F p x k hk]
      by_cases v : atlasWeight O A C x=0
      · rw [v,zero_smul,zero_smul]
      · rw [read C hC k hk v]
    · rw [chart_contribution_zero O A C F p x U]
      have z : atlasWeight O A C x = 0 := by simp [atlasWeight,periodicBump_zero O C x U]
      rw [z,zero_smul]
  unfold blendedNativeField
  simp only [ext,zero_smul,add_zero]
  rw [Finset.sum_congr rfl pair,← Finset.sum_smul,partition,one_smul]

theorem actual_masked_field_germ (A : FiniteNativeMaskAtlas O K) (F : ι → P×Coord→V)
    (E X : P×Coord→V) (q : P×Coord)
    (inner : q.2 ∈ ⋃ C ∈ A.charts, C.inner O)
    (read : ∀ p x, x ∈ ⋃ C ∈ A.charts, C.inner O →
      ∀ C ∈ A.charts, ∀ k : Lattice, x-latticeVector k∈closedBall C.center C.bump.rOut →
      atlasWeight O A C x≠0 → F C.nativeIndex (p,x-latticeVector k) = X (p,x)) :
    blendedNativeField O A F E =ᶠ[𝓝 q] X := by
  have o : IsOpen (⋃ C ∈ A.charts, C.inner O) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have N := continuous_snd.continuousAt.preimage_mem_nhds (o.mem_nhds inner)
  filter_upwards [N] with r hr
  exact actual_masked_field_readback O A F E X r.1 r.2 hr (read r.1 r.2 hr)

#print axioms closed_mask_support_inside_own_translates
#print axioms native_masks_common_moved_site_width
#print axioms physical_masked_blend_smooth_and_periodic
#print axioms actual_masked_field_readback
#print axioms actual_masked_field_germ

end
end RingMask
end SAQG.Sections.Gravity.Smooth9
