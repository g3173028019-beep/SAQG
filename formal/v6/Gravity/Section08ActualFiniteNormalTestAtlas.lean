import Gravity.Section08ActualNormalChartLocalFields
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A finite actual normal chart test atlas on one compact original
interior support. The source partition is nonnegative and sums to one
on the true original test, and each genuine transported scalar is
smooth, compact, and Lipschitz, with its exact original point weights. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP
open scoped Topology BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 3300000

structure ActualFiniteNormalTestAtlas (Γ : Coord→Connection Coord) (φ : Coord→ℝ) (r : ℝ) where
  J : Type
  finiteJ : Fintype J
  center : J→Coord
  centerMem : ∀ j,center j∈tsupport φ
  weight : J→Coord→ℝ
  positive : ∀ j x,0≤weight j x
  partition : letI := finiteJ; ∀ x,φ x≠0→∑ j : J,weight j x=1
  Ψ : J→Coord→Coord
  targetTest : J→Coord→ℝ
  smooth : ∀ j,ContDiff ℝ ∞ (targetTest j)
  compact : ∀ j,HasCompactSupport (targetTest j)
  lip : ∀ j,∃ L≥0,∀ x y,|targetTest j x-targetTest j y|≤L*‖x-y‖
  inner : ∀ j,tsupport (fun y=>weight j y*φ y)⊆ball (center j) (r/8)
  support : ∀ j,tsupport (targetTest j)⊆Ψ j '' tsupport (fun y=>weight j y*φ y)
  weightEq : ∀ j,(ball (center j) (r/2)).indicator (targetTest j ∘ Ψ j)=(fun y=>weight j y*φ y)
  inverse : ∀ j,∀ x∈ball (center j) (r/2),quadraticMetricChart (Γ (center j)) (center j) (Ψ j x)=x

theorem original_actual_finite_normal_test_atlas
    (Γ : Coord→Connection Coord) (φ : Coord→ℝ) (sm : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (r : ℝ) (hr : 0<r) (Γsmall : ∀ x∈tsupport φ,‖Γ x‖*r≤1/4) :
    Nonempty (ActualFiniteNormalTestAtlas Γ φ r) := by
  classical
  let X := tsupport φ
  obtain ⟨J,fJ,j,ρ,H,positive,part⟩ := original_compact_test_smooth_partition
    (fun c : X=>ball c.1 (r/8)) (fun _=>isOpen_ball) X compact
    (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (by positivity)⟩)
  let fin : Fintype J := fJ
  let c := fun k : J=>(j k).1
  let u := fun k x=>ρ k x*φ x
  have U (k : J) : tsupport (u k)⊆tsupport (ρ k) := by
    apply closure_mono
    exact fun x hx e=>hx (by change ρ k x*φ x=0; rw [e,zero_mul])
  have inner (k : J) : tsupport (u k)⊆ball (c k) (r/8) := (U k).trans (H k).2.2
  have comp (k : J) : HasCompactSupport (u k) := (H k).2.1.of_isClosed_subset isClosed_closure (U k)
  have S (k : J) : ContDiff ℝ ∞ (u k) := (H k).1.mul sm
  have all (k : J) := original_actual_normal_chart_transports_compact_local_test (Γ (c k)) (c k) r hr
    (Γsmall _ (j k).2) (u k) (S k) (comp k) ((inner k).trans (ball_subset_ball (by linarith)))
  choose Ψ w hs hc hsup hinv hW using all
  have L (k : J) : ∃ L≥0,∀ x y,|w k x-w k y|≤L*‖x-y‖ := by
    obtain ⟨C,Cp⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hc k) (hs k) (by simp)
    exact ⟨(C:ℝ),C.2,fun x y=>by simpa only [Real.norm_eq_abs] using Cp.norm_sub_le x y⟩
  have P : ∀ x,φ x≠0→∑ k : J,ρ k x=1 := fun x hx=>part x (subset_tsupport φ hx)
  exact ⟨⟨J,fJ,c,fun k=>(j k).2,ρ,positive,P,Ψ,w,hs,hc,L,inner,hsup,hW,hinv⟩⟩

#print axioms original_actual_finite_normal_test_atlas
end
end SAQG.Sections.Gravity.ReggeInterpolation
