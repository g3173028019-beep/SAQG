import S09Rows
import Gravity.MaterialCKPhysicalDriveFixedInitialPoint
import Gravity.MaterialCKActualBaselineProjection

/-! Solve the actual moving thirteen-row system first. The inverse acts
on a residual whose zeroth and first coefficients have just been computed.
In particular M' times the quiet acceleration is not discarded. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

open SAQG.Sections.Gravity.MaterialGramProjection
open SAQG.Quantum.MaterialRankClosure (Reference)
section General
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem invert_jet {M : ℝ → Matrix I I ℝ} {r u : ℝ → I → ℝ}
    (hM : AnalyticRows M 0) (hd : (M 0).det ≠ 0)
    (h : ∀ i, Vanishes (fun e => r e i - (M e *ᵥ u e) i)) :
    let g := fun e => (M e)⁻¹ *ᵥ r e - u e
    g 0 = 0 ∧ HasDerivAt g 0 0 := by
  intro g
  let f := fun e => r e - M e *ᵥ u e
  let G := fun e => (M e)⁻¹ *ᵥ f e
  have zero : f 0 = 0 := funext fun i => (h i).1
  have eq : G =ᶠ[𝓝 0] g := by
    filter_upwards [hM.det.continuousAt.eventually_ne hd] with e he
    unfold G f g
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he),
      Matrix.one_mulVec]
  refine ⟨by rw [←eq.eq_of_nhds]; unfold G; rw [zero,Matrix.mulVec_zero], ?_⟩
  suffices H : HasDerivAt G 0 0 from H.congr_of_eventuallyEq eq.symm
  rw [hasDerivAt_pi]
  intro i
  have J (j : I) : HasDerivAt (fun e => (M e)⁻¹ i j * f e j) 0 0 := by
    have F : HasDerivAt (fun e => f e j) 0 0 := (h j).2
    have H := ((hM.nonsing_inv hd i j).differentiableAt.hasDerivAt).fun_mul F
    simp only [zero,Pi.zero_apply,mul_zero,zero_add] at H
    exact H
  have H := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => J j)
  rw [Finset.sum_const_zero] at H
  exact H
end General

namespace Launch
variable {p : ChartParameters} (b : Launch p)

theorem undriven (W : Tangent) (hw : targetPair p.κ (N p b.q) W=0)
    (hD : (offsetDecodedMatrix p b.q).det ≠ 0) (hj : AnalyticCKJetAt b.jet 0)
    (hM : AnalyticAt ℝ (movingActualMark p) (b.q,b.s 2))
    (hd : (analyticCKMatrix p (b.jet 0) W).det ≠ 0) :
    let A := fun e => solvedPhysicalTemporalAcceleration p (b.jet e) quiet W
    A 0 = (-(Real.sinh p.η)^2) • N p b.q ∧
    HasDerivAt A ((-(2 * Real.sinh p.η * b.a)) • N p b.q) 0 := by
  intro A
  let M := fun e => analyticCKMatrix p (b.jet e) W
  let r := fun e => analyticCKRHS p (b.jet e) quiet
  have hm : AnalyticRows M 0 :=
    original_CK_actual_common_rows_joint_analytic p (j:=b.jet) (N:=fun _ => W) hj
      ⟨fun _ => analyticAt_const,analyticAt_const⟩ b.hF hM
  have H := invert_jet (M:=M) (r:=r) (u:=b.u) hm hd (b.all_rows W hw hD)
  let L := (offsetTangentLinear p b.q).toContinuousLinearMap
  have hE : (fun e => A e - b.candidate e) = L ∘ (fun e => (M e)⁻¹ *ᵥ r e - b.u e) := by
    funext e
    rw [Function.comp_apply,map_sub,←b.decodes e]
    rfl
  have d : HasDerivAt (fun e => A e - b.candidate e) 0 0 := by
    rw [hE]
    have D := L.hasFDerivAt.comp_hasDerivAt 0 H.2
    change HasDerivAt (L ∘ (fun e => (M e)⁻¹ *ᵥ r e - b.u e)) (L (0:FieldOffsets)) 0 at D
    rw [L.map_zero] at D
    exact D
  constructor
  · have e := congrFun hE 0
    change A 0 - b.candidate 0 = L ((M 0)⁻¹ *ᵥ r 0 - b.u 0) at e
    have z : (M 0)⁻¹ *ᵥ r 0 - b.u 0=0 := H.1
    rw [z,map_zero] at e
    rw [sub_eq_zero.mp e,candidate,speed,zero_mul,add_zero]
  · have D := d.fun_add (b.speedDeriv.smul_const (N p b.q))
    simp only [candidate,sub_add_cancel,zero_add] at D
    exact D

theorem projection (W : Tangent) (hw : targetPair p.κ (N p b.q) W=0)
    (hD : (offsetDecodedMatrix p b.q).det ≠ 0) (hj : AnalyticCKJetAt b.jet 0)
    (hM : AnalyticAt ℝ (movingActualMark p) (b.q,b.s 2))
    (hd : (analyticCKMatrix p (b.jet 0) W).det ≠ 0)
    (E : Tangent) (hE : targetPair p.κ (N p b.q) E=0) :
    let f := fun e => targetPair p.κ
      (actualCorrectedMovingNormal p.κ e (b.V 0) (vel p b.q b.d) E)
      (solvedPhysicalTemporalAcceleration p (b.jet e) quiet W)
    Vanishes f ∧ Tendsto (fun e => f e/e) (𝓝[≠] 0) (𝓝 0) := by
  intro f
  have h := b.undriven W hw hD hj hM hd
  dsimp only at h
  have ht : targetPair p.κ (b.V 0) (N p b.q) = 0 := by
    rw [V,b.v0,(arc_velocity p b.q b.phase T).1,time_no_width]
  have G := original_actual_moving_normal_undriven_projection_cancels p.κ
    (b.V 0) (vel p b.q b.d) E h.2
    (by rw [pairL,hE,mul_zero]) (by rw [h.1,pairR,ht,mul_zero])
    (by rw [h.1,pairR,targetPair_symm,hE,mul_zero])
  exact ⟨⟨G.1,G.2.1⟩,G.2.2⟩

#print axioms undriven
#print axioms projection
end Launch
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
