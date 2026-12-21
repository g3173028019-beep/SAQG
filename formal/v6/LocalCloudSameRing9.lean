import RingFinal9
import Gravity.Section09ActualVisitingCurlRing

/-! The common-control step: take one actual visiting history satisfying
both original strictness and positive curl. Tests refer to that visitor's
computed matrices, not a second witness or the zero-control baseline.
The local/cloud readback identifications enter explicitly. -/
noncomputable section
open Set Filter Matrix
open scoped Topology Matrix Matrix.Norms.Operator BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
open SAQG.Sections.Gravity.MaterialExterior SAQG.Sections.Gravity.MaterialCurl
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2800

def actualLocalRingVisitBlock {Q : PhysicalFourthRing} {τ : RingControls}
    (v : PhysicalFourthRingVisit Q τ) (y : ℝ) : M9 :=
  (fourthNativeFields Q.p v.Y v.normals).normalM Q.p.κ
    (fourthBasis temporalStages) (0,Q.angle y)

def actualLocalRingVisitComputed {Q : PhysicalFourthRing} {τ : RingControls}
    (v : PhysicalFourthRingVisit Q τ) (y : ℝ) : Mat4 :=
  (fourthNativeFields Q.p v.Y v.normals).C Q.p.κ (fourthBasis temporalStages) (0,Q.angle y)

attribute [local irreducible] actualLocalRingVisitBlock actualLocalRingVisitComputed

def actualRingStrictReadoutsContinuous (S0 : ℝ)
    (M : RingControls×ℝ→M9) (C : RingControls×ℝ→Mat4) : Prop :=
  ∀ y∈angularRing,
    ContinuousAt (fun u : RingControls×ℝ=>(M u).det) (0,y) ∧
    ContinuousAt (fun u : RingControls×ℝ=>(C u).det) (0,y) ∧
    ContinuousAt (fun u : RingControls×ℝ=>intervalSq S0 (C u)) (0,y)

theorem original_actual_ring_continuous_matrix_readbacks
    (S0 : ℝ) (M : RingControls×ℝ→M9) (C : RingControls×ℝ→Mat4)
    (h : ∀ y∈angularRing, ContinuousAt M (0,y) ∧ ContinuousAt C (0,y)) :
    actualRingStrictReadoutsContinuous S0 M C := by
  intro y hy
  let x : RingControls×ℝ := (0,y)
  have DM : Continuous (fun a : M9=>a.det) := (continuous_id : Continuous (id : M9→M9)).matrix_det
  have DC : Continuous (fun a : Mat4=>a.det) := (continuous_id : Continuous (id : Mat4→Mat4)).matrix_det
  refine ⟨?_,?_,?_⟩
  · exact (DM.continuousAt (x:=M x)).comp (h y hy).1
  · exact (DC.continuousAt (x:=C x)).comp (h y hy).2
  · exact ((interval_continuous S0).continuousAt (x:=C x)).comp (h y hy).2

private theorem compact_ring_control_strict_neighborhood
    (S0 : ℝ) (M : RingControls×ℝ→M9) (C : RingControls×ℝ→Mat4)
    (hc : actualRingStrictReadoutsContinuous S0 M C)
    (base : ∀ y∈angularRing,(M (0,y)).det≠0 ∧ 0<(C (0,y)).det ∧
      intervalSq S0 (C (0,y))<0) :
    ∃ ρ>0,∀ τ∈Metric.ball (0:RingControls) ρ,∀ y∈angularRing,
      (M (τ,y)).det≠0 ∧ 0<(C (τ,y)).det ∧ intervalSq S0 (C (τ,y))<0 := by
  have K : IsCompact angularRing := isCompact_Icc
  have S : ∀ᶠ τ : RingControls in 𝓝 0, ∀ y∈angularRing,
      (M (τ,y)).det≠0 ∧ 0<(C (τ,y)).det ∧ intervalSq S0 (C (τ,y))<0 := by
    apply uniform_of_local K
    intro y hy
    rw [← nhds_prod_eq]
    obtain ⟨m0,c0,i0⟩ := base y hy
    obtain ⟨hm,hd,hi⟩ := hc y hy
    have eM : ∀ᶠ u in 𝓝 ((0:RingControls),y), (M u).det≠0 :=
      hm.eventually (isOpen_ne.mem_nhds m0)
    have eD : ∀ᶠ u in 𝓝 ((0:RingControls),y), 0<(C u).det := hd.eventually (Ioi_mem_nhds c0)
    have eI : ∀ᶠ u in 𝓝 ((0:RingControls),y), intervalSq S0 (C u)<0 :=
      hi.eventually (Iio_mem_nhds i0)
    filter_upwards [eM,eD,eI] with u um ud ui
    exact ⟨um,ud,ui⟩
  exact Metric.mem_nhds_iff.mp S

theorem original_one_actual_ring_visit_strict_and_curl
    (Q : PhysicalFourthRing) (reg : PhysicalFourthRingRegular Q)
    (r : ℝ) (r0 : 0<r)
    (V : ∀ τ : RingControls,‖τ‖<r→PhysicalFourthRingVisit Q τ)
    (M : RingControls×ℝ→M9) (C : RingControls×ℝ→Mat4)
    (Mactual : ∀ τ (ht : ‖τ‖<r) y, y∈angularRing →
      M (τ,y)=actualLocalRingVisitBlock (V τ ht) y)
    (Cactual : ∀ τ (ht : ‖τ‖<r) y, y∈angularRing →
      C (τ,y)=actualLocalRingVisitComputed (V τ ht) y)
    (hc : actualRingStrictReadoutsContinuous Q.p.S0 M C)
    (base : ∀ y∈angularRing,(M (0,y)).det≠0 ∧ 0<(C (0,y)).det ∧
      intervalSq Q.p.S0 (C (0,y))<0) :
    ∃ τ : RingControls, ∃ ht : ‖τ‖<r, ∃ m>0,∀ y∈angularRing,
      (actualLocalRingVisitBlock (V τ ht) y).det≠0 ∧
      0<(actualLocalRingVisitComputed (V τ ht) y).det ∧
      intervalSq Q.p.S0 (actualLocalRingVisitComputed (V τ ht) y)<0 ∧
      m≤∑ i,((V τ ht).curl y i)^2 := by
  obtain ⟨ρ,ρ0,Hρ⟩ := compact_ring_control_strict_neighborhood Q.p.S0 M C hc base
  let R := min r ρ
  have R0 : 0<R := lt_min r0 ρ0
  have visited (τ : RingControls) (ht : ‖τ‖<R) : Nonempty (PhysicalFourthRingVisit Q τ) :=
    ⟨V τ (ht.trans_le (min_le_left _ _))⟩
  obtain ⟨_,_,τ,v,hτ,m,mp,hm⟩ :=
    original_actual_visiting_ring_avoids_zero_curl Q reg R R0 visited
  let h : ‖τ‖<r := hτ.trans_le (min_le_left _ _)
  -- All visits have the exact same affine curl at a fixed control.
  refine ⟨τ,h,m,mp,?_⟩
  intro y hy
  have Kτ : τ∈Metric.ball (0:RingControls) ρ := by
    simpa only [Metric.mem_ball,dist_zero_right] using hτ.trans_le (min_le_right _ _)
  obtain ⟨b,c,n⟩ := Hρ τ Kτ y hy
  rw [Mactual τ h y hy] at b
  rw [Cactual τ h y hy] at c n
  refine ⟨b,c,n,?_⟩
  rw [original_actual_visiting_ring_curl_is_same_affine Q reg (V τ h) y hy]
  have W := hm y hy
  rw [original_actual_visiting_ring_curl_is_same_affine Q reg v y hy] at W
  exact W

#print axioms original_actual_ring_continuous_matrix_readbacks
#print axioms original_one_actual_ring_visit_strict_and_curl
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
