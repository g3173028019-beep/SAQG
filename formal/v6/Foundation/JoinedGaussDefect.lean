import Foundation.EndpointColorTransport

/-! Actual joined-strip/finite-endpoint charge accounting in a
registered common gauge. All oriented endpoint fluxes and the
possible nonflat frame defect are explicit. The local colour
Hamiltonian plus a supplied exchange amplitude determines the
endpoint rate; equality with the incoming ribbon flux is a seam
law, not assumed to follow from static neutrality. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

structure JoinedColorStrip (K : ℝ → Mat3) where
  left : ℝ
  right : ℝ
  width : left ≤ right
  ρ : StripPoint → Mat3
  j : StripPoint → Mat3
  ρsmooth : ContDiff ℝ 1 ρ
  jsmooth : ContDiff ℝ 1 j
  A : ChartConnection StripPoint
  AtContinuous : Continuous (fun x => A x stripTime)
  frame : SmoothSU3 StripPoint
  parallel : IsSpatialParallelFrame frame A left right
  sourceConserved : ∀ t s, s ∈ Icc left right → stripCovariantDiv A ρ j (t,s) = 0
  leftMeets : Bool
  rightMeets : Bool
  leftTimeGauge : leftMeets = true → ∀ t, gaugeConnection frame A (t,left) stripTime = K t
  rightTimeGauge : rightMeets = true → ∀ t, gaugeConnection frame A (t,right) stripTime = K t

/-- This owner uses the actual connection coefficients of the verified
vector-gauged WZ plus compact kinetic action. Compact on-shellness
implies covariant source conservation by the local Ward identity. -/
noncomputable def actualOnShellJoinedColorStrip (K : ℝ → Mat3)
    (U G : SmoothSU3 StripPoint) (A : ChartConnection StripPoint) (c : Sym2 ℝ) (w l r : ℝ)
    (hlr : l ≤ r) (hρ : ContDiff ℝ 1 (actualStripDensity U A c w))
    (hj : ContDiff ℝ 1 (actualStripFlux U A c w))
    (hA : Continuous (fun x => A x stripTime)) (hg : IsSpatialParallelFrame G A l r)
    (leftMeets rightMeets : Bool)
    (hL : leftMeets = true → ∀ t, gaugeConnection G A (t,l) stripTime = K t)
    (hR : rightMeets = true → ∀ t, gaugeConnection G A (t,r) stripTime = K t)
    (hat : ∀ t s, s ∈ Icc l r → DifferentiableAt ℝ (fun x => A x stripTime) (t,s))
    (has : ∀ t s, s ∈ Icc l r → DifferentiableAt ℝ (fun x => A x stripSpace) (t,s))
    (hE : ∀ t s, s ∈ Icc l r → localCompactFieldCoefficient U A c w (t,s) stripTime stripSpace = 0) :
    JoinedColorStrip K where
  left := l
  right := r
  width := hlr
  ρ := actualStripDensity U A c w
  j := actualStripFlux U A c w
  ρsmooth := hρ
  jsmooth := hj
  A := A
  AtContinuous := hA
  frame := G
  parallel := hg
  sourceConserved t s hs := localConnection_conserved_onShell U A c w (t,s) stripTime stripSpace
    (hat t s hs) (has t s hs) (hE t s hs)
  leftMeets := leftMeets
  rightMeets := rightMeets
  leftTimeGauge := hL
  rightTimeGauge := hR

variable {K : ℝ → Mat3}

noncomputable def JoinedColorStrip.charge (D : JoinedColorStrip K) : ℝ → Mat3 :=
  stripIntegral (stripInFrame D.frame D.ρ) D.left D.right

noncomputable def JoinedColorStrip.leftOut (D : JoinedColorStrip K) (t : ℝ) : Mat3 :=
  -stripInFrame D.frame D.j (t,D.left)

noncomputable def JoinedColorStrip.rightOut (D : JoinedColorStrip K) (t : ℝ) : Mat3 :=
  stripInFrame D.frame D.j (t,D.right)

noncomputable def JoinedColorStrip.toEndpoint (D : JoinedColorStrip K) (t : ℝ) : Mat3 :=
  (if D.leftMeets then D.leftOut t else 0) + (if D.rightMeets then D.rightOut t else 0)

noncomputable def JoinedColorStrip.toExterior (D : JoinedColorStrip K) (t : ℝ) : Mat3 :=
  (if D.leftMeets then 0 else D.leftOut t) + (if D.rightMeets then 0 else D.rightOut t)

noncomputable def JoinedColorStrip.frameResidue (D : JoinedColorStrip K) (t : ℝ) : Mat3 :=
  stripIntegral (stripParallelDefect D.frame D.A K D.ρ) D.left D.right t

theorem JoinedColorStrip.outward_partition (D : JoinedColorStrip K) (t : ℝ) :
    D.toEndpoint t + D.toExterior t = D.leftOut t + D.rightOut t := by
  unfold JoinedColorStrip.toEndpoint JoinedColorStrip.toExterior
  cases D.leftMeets <;> cases D.rightMeets <;> simp [add_comm]

theorem JoinedColorStrip.charge_derivative (D : JoinedColorStrip K) (t : ℝ) :
    HasDerivAt D.charge
      (-D.toEndpoint t - D.toExterior t - D.frameResidue t - comm (K t) (D.charge t)) t := by
  have h := stripParallel_charge_balance D.frame D.A K D.ρ D.j D.ρsmooth D.jsmooth
    D.AtContinuous D.left D.right t D.width D.parallel (D.sourceConserved t)
  have he : -D.toEndpoint t - D.toExterior t = -(D.leftOut t + D.rightOut t) := by
    rw [neg_add,sub_eq_add_neg]
    have hP := congrArg (fun M : Mat3 => -M) (D.outward_partition t)
    simpa only [neg_add] using hP
  rw [he]
  unfold JoinedColorStrip.leftOut JoinedColorStrip.rightOut JoinedColorStrip.frameResidue JoinedColorStrip.charge
  convert h using 1 <;> abel

/-- One registered end fixes the common time gauge throughout a flat
parallel strip, and hence removes the frame residue. Registration
alone on an arbitrary curved strip does not remove the residue. -/
theorem JoinedColorStrip.frameResidue_zero_of_flat (D : JoinedColorStrip K)
    (hL : D.leftMeets = true)
    (hAt : ∀ x, DifferentiableAt ℝ (fun y => D.A y stripTime) x)
    (hAs : ∀ x, DifferentiableAt ℝ (fun y => D.A y stripSpace) x)
    (hFlat : ∀ t s : ℝ, s ∈ Icc D.left D.right → connectionCurvature D.A (t,s) stripTime stripSpace = 0)
    (t : ℝ) : D.frameResidue t = 0 := by
  unfold JoinedColorStrip.frameResidue stripIntegral
  calc
    _ = ∫ s in D.left..D.right, (0 : Mat3) := by
      apply intervalIntegral.integral_congr
      intro s hs
      simp only [uIcc_of_le D.width] at hs
      have he := stripParallel_time_constant_of_flat D.frame D.A D.left D.right
        D.parallel hAt hAs hFlat t s hs
      simp [stripParallelDefect,he,D.leftTimeGauge hL t,comm]
    _ = 0 := by simp

structure FiniteJoinedColorEndpoint (K : ℝ → Mat3) where
  hbar : ℝ
  hbar_pos : 0 < hbar
  state : ℝ → Mat3
  H : ℝ → Mat3
  exchange : ℝ → Mat3
  connection_skew : ∀ t, star (K t) = -K t
  H_hermitian : ∀ t, star (H t) = H t
  equation : ∀ t, HasDerivAt state
    (endpointSchrSkew hbar (H t) * state t - K t * state t + exchange t) t

noncomputable def FiniteJoinedColorEndpoint.charge (J : FiniteJoinedColorEndpoint K) (t : ℝ) : Mat3 :=
  endpointColorCharge J.hbar (J.state t)

noncomputable def FiniteJoinedColorEndpoint.internalRate (J : FiniteJoinedColorEndpoint K) (t : ℝ) : Mat3 :=
  comm (endpointSchrSkew J.hbar (J.H t)) (J.charge t)

noncomputable def FiniteJoinedColorEndpoint.exchangeRate (J : FiniteJoinedColorEndpoint K) (t : ℝ) : Mat3 :=
  endpointChargeExchange J.hbar (J.state t) (J.exchange t)

theorem FiniteJoinedColorEndpoint.charge_derivative (J : FiniteJoinedColorEndpoint K) (t : ℝ) :
    HasDerivAt J.charge (J.internalRate t - comm (K t) (J.charge t) + J.exchangeRate t) t :=
  endpointCharge_dynamics J.hbar J.state t (K t) (J.H t) (J.exchange t)
    (J.connection_skew t) (J.H_hermitian t) (J.equation t)

noncomputable def joinedGaussDefect {ι : Type*} [Fintype ι] (D : ι → JoinedColorStrip K)
    (J : FiniteJoinedColorEndpoint K) (t : ℝ) : Mat3 :=
  (∑ i, (D i).charge t)+J.charge t

noncomputable def joinedCutIncoming {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (t : ℝ) : Mat3 := ∑ i, (D i).toEndpoint t

noncomputable def joinedCutExterior {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (t : ℝ) : Mat3 := ∑ i, (D i).toExterior t

noncomputable def joinedCutFrameResidue {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (t : ℝ) : Mat3 := ∑ i, (D i).frameResidue t

noncomputable def joinedCutResidual {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (J : FiniteJoinedColorEndpoint K) (t : ℝ) : Mat3 :=
  J.internalRate t + J.exchangeRate t -
    joinedCutIncoming D t - joinedCutExterior D t - joinedCutFrameResidue D t

/-- Covariant time derivative of the actual integrated strip charge
plus actual finite endpoint source. Every signed boundary term is
present. Endpoint incidence/registration does not impose absorption. -/
theorem joinedGaussDefect_derivative {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (J : FiniteJoinedColorEndpoint K) (t : ℝ) :
    HasDerivAt (joinedGaussDefect D J)
      (joinedCutResidual D J t - comm (K t) (joinedGaussDefect D J t)) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (D i).charge_derivative t)
  have hcomm : (∑ i, comm (K t) ((D i).charge t)) = comm (K t) (∑ i, (D i).charge t) := by
    change (∑ i, stripCommCLM (K t) ((D i).charge t)) = stripCommCLM (K t) (∑ i, (D i).charge t)
    rw [map_sum]
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,hcomm] at hsum
  have h := hsum.add (J.charge_derivative t)
  unfold joinedGaussDefect joinedCutResidual joinedCutIncoming joinedCutExterior joinedCutFrameResidue
  rw [comm_add_right_noether]
  convert h using 1; abel

/-- A genuinely transported frame converts the covariant defect law
to a forced ordinary derivative; no boundary flux is dropped. -/
theorem joinedGaussDefect_transported_derivative {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (J : FiniteJoinedColorEndpoint K)
    (G : SmoothSU3 ℝ) (hG : IsSharedTimeTransport G K) (t : ℝ) :
    HasDerivAt (fun s => vectorAd G s (joinedGaussDefect D J s))
      (vectorAd G t (joinedCutResidual D J t)) t := by
  let Q := joinedGaussDefect D J
  have hQ := joinedGaussDefect_derivative D J t
  have hF := vectorAd_differentiable G hQ.differentiableAt
  have he : deriv (fun y => vectorAd G y (Q y)) t = vectorAd G t (joinedCutResidual D J t) := by
    rw [← fderiv_apply_one_eq_deriv]
    change dM (fun y => vectorAd G y (Q y)) t 1 = _
    have hD : dM Q t 1 = joinedCutResidual D J t-comm (K t) (Q t) := by
      rw [dM,fderiv_apply_one_eq_deriv,hQ.deriv]
    rw [vectorAd_derivative G Q t 1 hQ.differentiableAt,hD,hG t,vectorAd_sub,
      ← vectorAd_comm,sub_add_cancel]
  rw [← he]
  exact hF.hasDerivAt

theorem joinedGaussDefect_FTC_in_shared_frame {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (J : FiniteJoinedColorEndpoint K)
    (G : SmoothSU3 ℝ) (hG : IsSharedTimeTransport G K) (a b : ℝ)
    (hR : IntervalIntegrable (fun t => vectorAd G t (joinedCutResidual D J t)) volume a b) :
    (∫ t in a..b, vectorAd G t (joinedCutResidual D J t)) =
      vectorAd G b (joinedGaussDefect D J b) - vectorAd G a (joinedGaussDefect D J a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (f := fun t => vectorAd G t (joinedGaussDefect D J t))
    (f' := fun t => vectorAd G t (joinedCutResidual D J t))
    (fun t _ => joinedGaussDefect_transported_derivative D J G hG t) hR

/-- The seam law is an explicit independent input: the actual
finite endpoint charge-rate must equal the incoming transported
ribbon flux after other boundary and frame sources are accounted. -/
theorem joinedGaussDefect_zero_persists {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (J : FiniteJoinedColorEndpoint K)
    (G : SmoothSU3 ℝ) (hG : IsSharedTimeTransport G K)
    (hAbsorb : ∀ t, J.internalRate t + J.exchangeRate t = joinedCutIncoming D t)
    (hExt : ∀ t, joinedCutExterior D t = 0) (hFrame : ∀ t, joinedCutFrameResidue D t = 0)
    (t₀ t : ℝ) (h₀ : joinedGaussDefect D J t₀ = 0) : joinedGaussDefect D J t = 0 := by
  have hz (s : ℝ) : joinedCutResidual D J s = 0 := by
    unfold joinedCutResidual
    rw [hAbsorb s,hExt s,hFrame s,sub_self,sub_zero,sub_zero]
  have hD (s : ℝ) : HasDerivAt (fun r => vectorAd G r (joinedGaussDefect D J r)) 0 s := by
    have h := joinedGaussDefect_transported_derivative D J G hG s
    simpa [hz s,vectorAd] using h
  have he := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt) (fun s => (hD s).deriv) t t₀
  rw [h₀,show vectorAd G t₀ 0 = 0 by simp [vectorAd]] at he
  calc
    joinedGaussDefect D J t =
      vectorAd (inverseGauge G) t (vectorAd G t (joinedGaussDefect D J t)) :=
        (vectorAd_inverse_cancel' G t _).symm
    _ = 0 := by rw [he]; simp [vectorAd]

/-- Conversely, maintaining zero defect forces the no-leak seam
balance. Nonzero incoming flux cannot disappear in a charge-
conserving isolated endpoint simply because the initial cut is
neutral. -/
theorem joinedGaussDefect_zero_requires_absorption {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (J : FiniteJoinedColorEndpoint K)
    (hz : ∀ t, joinedGaussDefect D J t = 0) (t : ℝ) :
    J.internalRate t + J.exchangeRate t =
      joinedCutIncoming D t + joinedCutExterior D t + joinedCutFrameResidue D t := by
  have h := joinedGaussDefect_derivative D J t
  have he : joinedGaussDefect D J = fun _ => 0 := funext hz
  rw [he,comm,zero_mul,mul_zero,sub_zero,sub_zero] at h
  have hh : joinedCutResidual D J t = 0 := h.unique (hasDerivAt_const t 0)
  unfold joinedCutResidual at hh
  exact (sub_eq_zero.mp (show _ - _ = 0 by
    linear_combination (norm := abel) hh))

theorem joinedGaussDefect_isolatedEndpoint_cannot_absorb {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (J : FiniteJoinedColorEndpoint K)
    (hz : ∀ t, joinedGaussDefect D J t = 0) (t : ℝ)
    (hF : J.exchange t = 0) (hH : J.internalRate t = 0)
    (hExt : joinedCutExterior D t = 0) (hFrame : joinedCutFrameResidue D t = 0) :
    joinedCutIncoming D t = 0 := by
  have h := joinedGaussDefect_zero_requires_absorption D J hz t
  have hExchange : J.exchangeRate t = 0 := by
    simp [FiniteJoinedColorEndpoint.exchangeRate,hF,endpointChargeExchange,endpointDensityExchange,
      projectTracelessColor]
  simpa [hH,hExchange,hExt,hFrame] using h.symm

end SAQG.Foundation.WessZumino
