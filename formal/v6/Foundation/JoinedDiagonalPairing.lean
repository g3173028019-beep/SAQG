import Foundation.JoinedGaussDefect

/-! The integrated same-cut Gauss constraint is tested by the actual
negative-real-trace pair, not by an unrelated scalar charge. The
finite endpoint contribution is the action's actual time-connection
derivative. This module identifies the integrated local responses;
it does not supply a new unconstrained gravity/Gauss evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

noncomputable def joinedSourcePairCLM (R : Mat3) : Mat3 →L[ℝ] ℝ :=
  (show Mat3 →ₗ[ℝ] ℝ from
    { toFun := fun Q => cutTracePair Q R
      map_add' P Q := cutTracePair_add_left P Q R
      map_smul' c P := cutTracePair_smul_left c P R }).toContinuousLinearMap

theorem JoinedColorStrip.charge_pair_integral {K : ℝ → Mat3} (D : JoinedColorStrip K)
    (R : Mat3) (t : ℝ) :
    cutTracePair (D.charge t) R =
      ∫ s in D.left..D.right, cutTracePair (stripInFrame D.frame D.ρ (t,s)) R := by
  have hi := stripIntervalIntegrable (stripInFrame D.frame D.ρ)
    (stripInFrame_contDiff D.frame D.ρ D.ρsmooth).continuous D.left D.right t
  exact ((joinedSourcePairCLM R).intervalIntegral_comp_comm hi).symm

/-- A fixed diagonal test in the shared frame pulls back to a genuine
temporal, not spatial, connection variation on each local chart. -/
noncomputable def joinedPulledTimeTest (G : SmoothSU3 StripPoint) (R : Mat3) :
    ChartConnection StripPoint := fun x a => a.1 • vectorAd (inverseGauge G) x R

theorem actualStrip_sharedFrame_timeVariation (U G : SmoothSU3 StripPoint)
    (A : ChartConnection StripPoint) (c : Sym2 ℝ) (w : ℝ) (R : Mat3) (x : StripPoint) :
    HasDerivAt (fun ε => localFaceConnectionDensity U
      (affineConnection A (joinedPulledTimeTest G R) ε) c w stripTime stripSpace x)
      (cutTracePair (stripInFrame G (actualStripDensity U A c w) x) R) 0 := by
  have hs : joinedPulledTimeTest G R x stripSpace = 0 := by simp [joinedPulledTimeTest,stripSpace]
  have ht : joinedPulledTimeTest G R x stripTime = vectorAd (inverseGauge G) x R := by
    simp [joinedPulledTimeTest,stripTime]
  have h := localFaceCharge_hasDerivAt U A (joinedPulledTimeTest G R) c w stripTime stripSpace x hs
  rw [ht,← cutTracePair_vectorAd G x,vectorAd_inverse_cancel] at h
  exact h

theorem actualJoinedDiagonal_pairing {K : ℝ → Mat3} {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (J : FiniteJoinedColorEndpoint K) (R : Mat3) (t : ℝ)
    (hR : R ∈ su3SourceSpace) :
    cutTracePair (joinedGaussDefect D J t) R =
      (∑ i, ∫ s in (D i).left..(D i).right, cutTracePair
        (stripInFrame (D i).frame (D i).ρ (t,s)) R) +
      deriv (fun ε : ℝ => endpointColorActionDensity J.hbar (K t+ε • R) (J.H t)
        (J.state t) (deriv J.state t)) 0 := by
  have hEnd := endpointColorActionDensity_connection_variation J.hbar (K t) (J.H t)
    (J.state t) (deriv J.state t) R hR
  rw [hEnd.deriv]
  unfold joinedGaussDefect FiniteJoinedColorEndpoint.charge
  rw [cutTracePair_add_left,cutTracePair_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => (D i).charge_pair_integral R t)

theorem JoinedColorStrip.charge_mem_su3 {K : ℝ → Mat3} (D : JoinedColorStrip K)
    (hρ : ∀ x, D.ρ x ∈ su3SourceSpace) (t : ℝ) : D.charge t ∈ su3SourceSpace := by
  let F := stripInFrame D.frame D.ρ
  have hF (x : StripPoint) : F x ∈ su3SourceSpace := su3SourceSpace_ad D.frame x (hρ x)
  have hi := stripIntervalIntegrable F (stripInFrame_contDiff D.frame D.ρ D.ρsmooth).continuous D.left D.right t
  change star (∫ s in D.left..D.right, F (t,s)) = -(∫ s in D.left..D.right, F (t,s)) ∧
    (Matrix.trace (∫ s in D.left..D.right, F (t,s))) = 0
  constructor
  · change daggerCLM (∫ s in D.left..D.right, F (t,s)) = _
    rw [← daggerCLM.intervalIntegral_comp_comm hi,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    exact (hF (t,s)).1
  · change traceCLM (∫ s in D.left..D.right, F (t,s)) = _
    rw [← traceCLM.intervalIntegral_comp_comm hi]
    simp only [show ∀ s : ℝ, traceCLM (F (t,s)) = 0 from fun s => (hF (t,s)).2,
      intervalIntegral.integral_zero]

theorem joinedDiagonalGauss_vanishes_iff {K : ℝ → Mat3} {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (J : FiniteJoinedColorEndpoint K) (t : ℝ)
    (hρ : ∀ i x, (D i).ρ x ∈ su3SourceSpace) :
    (∀ R ∈ su3SourceSpace, cutTracePair (joinedGaussDefect D J t) R = 0) ↔
      joinedGaussDefect D J t = 0 := by
  have hmem : joinedGaussDefect D J t ∈ su3SourceSpace :=
    su3SourceSpace.add_mem (su3SourceSpace.sum_mem (fun i _ => (D i).charge_mem_su3 (hρ i) t))
      (endpointColorCharge_mem_su3 J.hbar (J.state t))
  constructor
  · intro h
    exact cutTracePair_self_zero_of_su3 hmem (h _ hmem)
  · intro h R _
    simp [h,cutTracePair]

end SAQG.Foundation.WessZumino
