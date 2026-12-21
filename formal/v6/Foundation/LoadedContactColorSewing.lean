import Foundation.ContactColorSewing
import Foundation.LoadedCompactEuler
import Foundation.JoinedDiagonalPairing

/-! Specialization of the sewn contact law to the actual determinant
ribbon. The same regular `q+κ⟨j,j⟩` defines the kinetic coefficient
in the field Euler equation and the transported source. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

noncomputable def loadedCapStripCoefficients (T κ : ℝ) (q : C1FaceCoefficients StripPoint)
    (U : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (ha : ContDiff ℝ 1 (fun x => A x stripTime))
    (hb : ContDiff ℝ 1 (fun x => A x stripSpace))
    (hd : ∀ x, ((loadedCompactGammaField κ q U A stripTime stripSpace ha hb).form x).det < 0) :
    C1FaceCoefficients StripPoint :=
  auxiliaryCompactCoefficients T κ (loadedCompactGammaField κ q U A stripTime stripSpace ha hb) hd

structure LoadedCapStrip (K : ℝ → Mat3) where
  T : ℝ
  κ : ℝ
  w : ℝ
  tension_pos : 0 < T
  calibrated : T*κ = 3*w
  q : C1FaceCoefficients StripPoint
  U : SmoothSU3 StripPoint
  connection : SpecialUnitaryConnection StripPoint
  ha : ContDiff ℝ 1 (fun x => connection.chart x stripTime)
  hb : ContDiff ℝ 1 (fun x => connection.chart x stripSpace)
  lorentz : ∀ x, ((loadedCompactGammaField κ q U connection.chart stripTime stripSpace ha hb).form x).det < 0
  density_smooth : ContDiff ℝ 1 (actualVariableStripDensity U connection.chart
    (loadedCapStripCoefficients T κ q U connection.chart ha hb lorentz) w)
  flux_smooth : ContDiff ℝ 1 (actualVariableStripFlux U connection.chart
    (loadedCapStripCoefficients T κ q U connection.chart ha hb lorentz) w)
  l : ℝ
  r : ℝ
  width : l ≤ r
  G : SmoothSU3 StripPoint
  parallel : IsSpatialParallelFrame G connection.chart l r
  leftMeets : Bool
  rightMeets : Bool
  left_registered : leftMeets = true → ∀ t, gaugeConnection G connection.chart (t,l) stripTime = K t
  right_registered : rightMeets = true → ∀ t, gaugeConnection G connection.chart (t,r) stripTime = K t
  Euler : ∀ t s, s ∈ Icc l r → variableCompactFieldCoefficient U connection.chart
    (loadedCapStripCoefficients T κ q U connection.chart ha hb lorentz) w (t,s) stripTime stripSpace = 0

variable {K : ℝ → Mat3}

noncomputable def LoadedCapStrip.owner (D : LoadedCapStrip K) : JoinedColorStrip K :=
  actualOnShellVariableJoinedColorStrip K D.U D.G D.connection.chart
    (loadedCapStripCoefficients D.T D.κ D.q D.U D.connection.chart D.ha D.hb D.lorentz)
    D.w D.l D.r D.width D.density_smooth D.flux_smooth D.ha.continuous D.parallel
    D.leftMeets D.rightMeets D.left_registered D.right_registered
    (fun t s _ => D.ha.differentiable (by decide) (t,s))
    (fun t s _ => D.hb.differentiable (by decide) (t,s)) D.Euler

/-- Actual loaded fields and a stationary finite contact on the
same common gauge: no exterior or frame residue and initial zero
Gauss defect imply persistence exactly when the net registered
ribbon flux vanishes. Individual end torques need not vanish. -/
theorem loadedCapSewing_preservation_iff_flux {ι : Type*} [Fintype ι]
    (D : ι → LoadedCapStrip K) (C : StationaryColorCap K)
    (G : SmoothSU3 ℝ) (hG : IsSharedTimeTransport G K)
    (t₀ : ℝ) (h₀ : joinedCapGaussDefect (fun i => (D i).owner) C t₀ = 0)
    (hExt : ∀ t, joinedCutExterior (fun i => (D i).owner) t = 0)
    (hFrame : ∀ t, joinedCutFrameResidue (fun i => (D i).owner) t = 0) :
    (∀ t, joinedCapGaussDefect (fun i => (D i).owner) C t = 0) ↔
    (∀ t, joinedCutIncoming (fun i => (D i).owner) t = 0) :=
  joinedCapGaussDefect_zero_iff_matched_flux _ C G hG t₀ h₀ hExt hFrame


theorem loadedCapOwner_charge_mem (D : LoadedCapStrip K) (t : ℝ) :
    D.owner.charge t ∈ su3SourceSpace := by
  apply D.owner.charge_mem_su3
  intro x
  exact localFaceCharge_mem_su3SourceSpace D.U D.connection
    ((loadedCapStripCoefficients D.T D.κ D.q D.U D.connection.chart D.ha D.hb D.lorentz).form x)
    D.w stripTime stripSpace x

noncomputable def loadedCapDiagonalVariation {ι : Type*} [Fintype ι]
    (D : ι → LoadedCapStrip K) (C : StationaryColorCap K) (R : Mat3) (t : ℝ) : ℝ :=
  (∑ i, ∫ s in (D i).owner.left..(D i).owner.right, cutTracePair
      (stripInFrame (D i).owner.frame (D i).owner.ρ (t,s)) R) +
    deriv (fun ε : ℝ => capColorAction C.hbar C.core C.gap
        (K t+ε • R) (C.state t) (C.velocity t)) 0

theorem loadedCapDiagonalVariation_is_pairing {ι : Type*} [Fintype ι]
    (D : ι → LoadedCapStrip K) (C : StationaryColorCap K) (R : Mat3) (t : ℝ)
    (hR : R ∈ su3SourceSpace) :
    loadedCapDiagonalVariation D C R t =
      cutTracePair (joinedCapGaussDefect (fun i => (D i).owner) C t) R := by
  unfold loadedCapDiagonalVariation joinedCapGaussDefect
  rw [(capColor_connection_variation C.hbar C.core C.gap (K t) (C.state t) (C.velocity t)
    R hR).deriv,cutTracePair_add_left,cutTracePair_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => ((D i).owner.charge_pair_integral R t).symm)

theorem loadedCapDiagonalVariation_zero_iff {ι : Type*} [Fintype ι]
    (D : ι → LoadedCapStrip K) (C : StationaryColorCap K) (t : ℝ) :
    (∀ R ∈ su3SourceSpace, loadedCapDiagonalVariation D C R t = 0) ↔
      joinedCapGaussDefect (fun i => (D i).owner) C t = 0 := by
  have hmem : joinedCapGaussDefect (fun i => (D i).owner) C t ∈ su3SourceSpace :=
    su3SourceSpace.add_mem (su3SourceSpace.sum_mem (fun i _ => loadedCapOwner_charge_mem (D i) t))
      (capDiagonalCharge_mem C.hbar (C.state t))
  constructor
  · intro h
    have he := h _ hmem
    rw [loadedCapDiagonalVariation_is_pairing D C _ t hmem] at he
    exact cutTracePair_self_zero_of_su3 hmem he
  · intro h R hR
    rw [loadedCapDiagonalVariation_is_pairing D C R t hR,h]
    simp [cutTracePair]

end SAQG.Foundation.WessZumino
