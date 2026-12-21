import Gravity.CollisionFieldEvolution
import Gravity.CollisionBeaconBounds
import Gravity.CollisionMatter

/-! The source same-empty-weight experiment has two actual held preparations.
Existing lemmas are composed using the very same area histories, physical
beacon rates, load normalization and measured determinant stress. -/
namespace SAQG.Sections.Gravity.Collision
open Set MeasureTheory
open scoped Interval
noncomputable section

structure HeldCollision (G : ClockLaw) (R : CutRectangle) where
  N : ℝ
  screenDomain : Set (ℝ×ℝ)
  quietWeight : (ℝ×ℝ)→ℝ
  shared : CutJet
  split : CutJet
  sharing : ℝ→ℝ→MatterPoint
  left : ℝ→ℝ→MatterPoint
  right : ℝ→ℝ→MatterPoint
  quiet : ∀ y∈screenDomain,2*N≤quietWeight y
  sharedPos : shared.RegularOn R
  splitPos : split.RegularOn R
  sample : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,
    (sharing u v).N=N ∧ (left u v).N=N ∧ (right u v).N=N ∧
    (sharing u v).m=beaconRate shared.σ u v ∧
    (left u v).m=beaconRate split.σ u v ∧ (right u v).m=beaconRate split.σ u v ∧
    (left u v).q=0 ∧ (right u v).p=0
  incomingLeftStress : ∀ u∈Icc R.u0 R.u1,
    (sharing u R.v0).Juu=(left u R.v0).Juu+(right u R.v0).Juu
  incomingRightStress : ∀ v∈Icc R.v0 R.v1,
    (sharing R.u0 v).Jvv=(left R.u0 v).Jvv+(right R.u0 v).Jvv
  incomingArea : SameIncoming R shared.r split.r
  incomingMetric : SameIncoming R shared.σ split.σ
  sharedLaws : G.holdsOnHeldZeroPotential shared R (fun u v=>(sharing u v).Juv)
  splitLaws : G.holdsOnHeldZeroPotential split R (fun u v=>(left u v).Juv+(right u v).Juv)
  chargeEdgeS : IntervalIntegrable (fun u=>G.chargeU shared u R.v1-G.chargeU shared u R.v0)
    volume R.u0 R.u1
  chargeEdgeP : IntervalIntegrable (fun u=>G.chargeU split u R.v1-G.chargeU split u R.v0)
    volume R.u0 R.u1
  beaconEdgeS : IntervalIntegrable (fun u=>G.beaconFieldU shared u R.v1-G.beaconFieldU shared u R.v0)
    volume R.u0 R.u1
  beaconEdgeP : IntervalIntegrable (fun u=>G.beaconFieldU split u R.v1-G.beaconFieldU split u R.v0)
    volume R.u0 R.u1
  J_regular : R.regularIntegrals (fun u v=>(sharing u v).Juv)
  wJ_regular : R.regularIntegrals (fun u v=>clockWeight G.Z G.Xp (shared.r u v)*(sharing u v).Juv)

def HeldCollision.J {G R} (H : HeldCollision G R) (u v : ℝ) : ℝ := (H.sharing u v).Juv

theorem actual_split_field_zero_mixed {G R} (H : HeldCollision G R) :
    G.holdsOnHeldZeroPotential H.split R (fun _ _=>0) := by
  intro u U v V
  obtain ⟨_,_,_,_,_,_,A,B⟩ := H.sample u U v V
  have E := H.splitLaws u U v V
  simpa only [split_ribbons_zero_mixed _ _ A B] using E

/-- Single integrated result in the original held state: the actual charge
memory and gravitational-clock reading refer to the same positive J_uv. -/
theorem original_same_empty_weight_collision {G R} (H : HeldCollision G R) :
    G.X (H.shared.r R.u1 R.v1)-G.X (H.split.r R.u1 R.v1)=R.integrate H.J/2 ∧
    beaconComparison R H.shared.σ H.split.σ =
      clockPrimitive G.Z G.Xp (H.shared.r R.u1 R.v1)-
        clockPrimitive G.Z G.Xp (H.split.r R.u1 R.v1)+
        R.integrate (fun u v=>clockWeight G.Z G.Xp (H.shared.r u v)*H.J u v)/2 := by
  have S := original_held_charge_jet G H.shared R H.J H.sharedPos H.sharedLaws
    (fun u U=>(H.J_regular.1 u U).div_const 2) H.chargeEdgeS
  have P := original_held_charge_jet G H.split R (fun _ _=>0) H.splitPos
    (actual_split_field_zero_mixed H) (fun _ _=>by simp) H.chargeEdgeP
  have CS : SameIncoming R (G.charge H.shared) (G.charge H.split) := by
    exact ⟨fun v V=>congrArg G.X (H.incomingArea.low_u v V),
      fun u U=>congrArg G.X (H.incomingArea.low_v u U)⟩
  have S' := original_held_beacon_jet G H.shared R H.J H.sharedPos H.sharedLaws
    (fun u U=>(H.wJ_regular.1 u U).neg.div_const 2) H.beaconEdgeS
  have P' := original_held_beacon_jet G H.split R (fun _ _=>0) H.splitPos
    (actual_split_field_zero_mixed H) (fun _ _=>by simp) H.beaconEdgeP
  have CB : SameIncoming R (G.beaconField H.shared) (G.beaconField H.split) := by
    constructor
    · intro v V
      unfold ClockLaw.beaconField
      rw [H.incomingArea.low_u v V,H.incomingMetric.low_u v V]
    · intro u U
      unfold ClockLaw.beaconField
      rw [H.incomingArea.low_v u U,H.incomingMetric.low_v u U]
  change MixedJet R (fun u v=>G.X (H.split.r u v)) (G.chargeU H.split)
    (fun _ _=>(0:ℝ)/2) at P
  change MixedJet R (fun u v=>2*H.split.σ u v+clockPrimitive G.Z G.Xp (H.split.r u v))
    (G.beaconFieldU H.split) (fun u v=> -(clockWeight G.Z G.Xp (H.split.r u v)*0)/2) at P'
  refine ⟨?_,?_⟩
  · exact actual_integrated_charge_memory R G.X H.shared.r H.split.r _
      _ H.J S (by simpa only [zero_div] using P) CS
  · exact actual_finite_beacon_area_bulk R (clockPrimitive G.Z G.Xp)
      (clockWeight G.Z G.Xp) H.shared.r H.split.r H.shared.σ H.split.σ _ _ H.J
      S' (by simpa only [mul_zero,neg_zero,zero_div] using P') CB

theorem actual_shared_genuine_overlap_positive {G R} (H : HeldCollision G R)
    (U : ∀ u∈Icc R.u0 R.u1,ContinuousOn (H.J u) (Icc R.v0 R.v1))
    (V : ContinuousOn (fun u=>∫ v in R.v0..R.v1,H.J u v) (Icc R.u0 R.u1))
    (u v : ℝ) (uI : u∈Ioo R.u0 R.u1) (vI : v∈Ioo R.v0 R.v1)
    (N : 0<(H.sharing u v).N) (p : (H.sharing u v).p≠0) (q : (H.sharing u v).q≠0) :
    0<R.integrate H.J := by
  have P (s : ℝ) (S : s∈Icc R.u0 R.u1) (t : ℝ) (T : t∈Icc R.v0 R.v1) :
      0≤H.J s t := (shared_mixed_nonnegative_and_support (H.sharing s t)).2.2.1
  have Q : 0<H.J u v :=
    (shared_mixed_nonnegative_and_support (H.sharing u v)).2.2.2.2 ⟨N,p,q⟩
  have A (s : ℝ) (S : s∈Icc R.u0 R.u1) :
      0≤∫ t in R.v0..R.v1,H.J s t :=
    intervalIntegral.integral_nonneg R.v_nonempty (P s S)
  have E : 0<∫ t in R.v0..R.v1,H.J u t := by
    have B := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (vI.1.trans vI.2) continuousOn_const (U u ⟨uI.1.le,uI.2.le⟩)
      (fun x X=>P u ⟨uI.1.le,uI.2.le⟩ x (Ioc_subset_Icc_self X)) ⟨v,Ioo_subset_Icc_self vI,Q⟩
    simpa only [intervalIntegral.integral_zero] using B
  have F := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (uI.1.trans uI.2) continuousOn_const V
    (fun x X=>A x (Ioc_subset_Icc_self X)) ⟨u,Ioo_subset_Icc_self uI,E⟩
  simpa only [CutRectangle.integrate,intervalIntegral.integral_zero] using F

theorem actual_shared_later_area_larger {G R} (H : HeldCollision G R)
    (J : 0<R.integrate H.J) : H.split.r R.u1 R.v1<H.shared.r R.u1 R.v1 := by
  have A := H.sharedPos.area R.u1 ⟨R.u_nonempty,le_rfl⟩ R.v1 ⟨R.v_nonempty,le_rfl⟩
  have B := H.splitPos.area R.u1 ⟨R.u_nonempty,le_rfl⟩ R.v1 ⟨R.v_nonempty,le_rfl⟩
  have X : StrictMonoOn G.X (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun r R=>(G.dx r R).continuousAt.continuousWithinAt
    · intro r R
      have K : 0<r := interior_subset R
      rw [(G.dx r K).deriv]
      exact G.xp_pos r K
  have C := (original_same_empty_weight_collision H).1
  by_contra N
  have K := X.monotoneOn A B (le_of_not_gt N)
  linarith

#print axioms actual_split_field_zero_mixed
#print axioms original_same_empty_weight_collision
#print axioms actual_shared_genuine_overlap_positive
#print axioms actual_shared_later_area_larger
end
end SAQG.Sections.Gravity.Collision
