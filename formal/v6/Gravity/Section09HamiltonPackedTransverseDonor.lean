import Gravity.Section09HamiltonPackedDonorCollar
import Gravity.Section09MovingTransverseTargetCollar

/-! Feed the literal state-independent transverse mask into the actual
packed periodic W / moved ξ construction. Projecting the support is
legitimate even off the native plane: transverse multiplication only
shrinks support and cannot introduce extra periodic copies. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter Metric Matrix
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

theorem original_transverse_donor_target_support_projection
    (θ : TorusCover→ℝ) (b : ContDiffBump (0:FieldOffsets)) (wgt : MovingInput→ℝ)
    (literal : ∀ q,wgt q=θ (cover spacetimeChart q)*b q.2)
    (q : MovingInput) (hq : q∈tsupport wgt) :
    spacetimeChart q.1∈tsupport θ := by
  have E : wgt = fun y => nativeLiftWeight θ y * b y.2 := funext literal
  rw [E] at hq
  have J : q∈tsupport (nativeLiftWeight θ) := tsupport_mul_subset_left hq
  exact original_native_lift_weight_support θ q J

variable {I : Type*} {O : I→Set Spacetime}
variable {L : Moving9.Site MovingInput} {V : Set MovingInput}

/-- A direct specialization of the actual donor packed theorem. Its
new inputs match a single output of the finite transverse collar result:
literal Wgt, the unchanged Valid Site, and actual support inclusion.
In particular there is no separate projection or closed-ball assumption. -/
theorem original_Hamilton_transverse_collared_donor_piece_is_smooth_periodic
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (Cj : NativeMaskChart (physicalChartDomains O))
    (valid : L.Valid V) [DecidablePred (·∈V)]
    (Ψ Φ : TorusCover→TorusCover) (left : Function.LeftInverse Φ Ψ)
    (right : Function.RightInverse Φ Ψ)
    (smoothΨ : ContDiff ℝ ∞ Ψ) (continuousΦ : Continuous (hActualAxialMap Φ))
    (e : Fin 4→MovingInput→L[ℝ]ℝ)
    (b : ContDiffBump (0:FieldOffsets)) (wgt : MovingInput→ℝ)
    (literal : ∀ q,wgt q=originalNativeTargetWeight (physicalChartDomains O) A Cj
      (cover spacetimeChart q)*b q.2)
    (h : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ)
    (inside : transportedTargetSupport (hActualAxialMap Φ) wgt⊆V)
    (metric : ∀ q∈V,MaterialSmoothRows
      (actualMaterialTensorPullback (hActualAxialMap Φ) L.d e (targetMetricShare wgt h)) q)
    (mark : ∀ q∈V,ContDiffAt ℝ ∞ (targetMarkShare wgt m) q)
    (ε : ℝ) (pε : 0≤ε) (disp : ∀ y,dist (Ψ y) y≤ε)
    (small : Cj.bump.rOut+ε<1/2) :
    let u := actualMaterialTensorPullback (hActualAxialMap Φ) L.d e (targetMetricShare wgt h)
    let v := targetMarkShare wgt m
    let W := extendCorrectionByZero V (L.correction u v)
    let ξ := extendCorrectionByZero V (L.shift u v)
    ContDiff ℝ ∞ (periodizedNativeDonor Ψ W ξ) ∧
    (∀ x k,periodizedNativeDonor Ψ W ξ (x+torusLattice k)=periodizedNativeDonor Ψ W ξ x) ∧
    (∀ x k,x-latticeVector k∈closedBall Cj.center (Cj.bump.rOut+ε) →
      periodizedNativeDonor Ψ W ξ x=packedNativeDonorLocal Ψ W ξ (x-latticeVector k)) ∧
    (∀ x,x∉translates Cj.center (Cj.bump.rOut+ε) → periodizedNativeDonor Ψ W ξ x=0) := by
  let θ := originalNativeTargetWeight (physicalChartDomains O) A Cj
  have projected (q : MovingInput) (hq : q∈tsupport wgt) : spacetimeChart q.1∈tsupport θ :=
    original_transverse_donor_target_support_projection θ b wgt literal q hq
  have supp : tsupport θ ⊆ closedBall Cj.center Cj.bump.rOut :=
    original_native_target_weight_closed_support (physicalChartDomains O) A Cj
  exact original_Hamilton_localized_donor_piece_is_smooth_periodic valid Ψ Φ left right
    smoothΨ continuousΦ e θ wgt projected h m inside metric mark Cj.center Cj.bump.rOut
    ε pε supp disp small

#print axioms original_transverse_donor_target_support_projection
#print axioms original_Hamilton_transverse_collared_donor_piece_is_smooth_periodic
end SAQG.Sections.Gravity.Hamilton09
