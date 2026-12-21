import Gravity.MaterialQuietActualAngular
import Quantum.MaterialExtrinsic

/-! Actual quiet transverse currents of the same literal source field
that enters the measured row matrix. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1000000

theorem literal_quiet_compact_equals_native_family (p : ChartParameters) (t x z y : ℝ) :
    movingU p ((t,x,z,y),0)=material p.κ p.k p.θ p.S0 p.d p.a p.b 0 0 x y z := by
  rw [literal_quiet_compact_separated,actual_reference_and_middle_frame]
  simp [literalQuietB,sourceZc,sourceBar,sourceFs,centralSource,axialSource,cx,cz,E_zero,
    Matrix.mul_one,Matrix.mul_assoc]

theorem literal_quiet_inverse_equals_native (p : ChartParameters) (y : ℝ) :
    movingInv p (materialRingPoint y,0)=baseInverse p.θ 0 0 y := by
  let q : MovingInput := (materialRingPoint y,0)
  let C := baseInverse p.θ 0 0 y
  have hL := moving_actual_inverse p q
  have hR : movingU p q*C=1 := by
    change movingU p ((0,0,0,y),0)*C=1
    rw [literal_quiet_compact_equals_native_family]
    exact (actual_equator_inverse p.κ p.k p.θ p.S0 p.d p.a p.b 0 0 y).2
  calc
    movingInv p q=movingInv p q*1 := (Matrix.mul_one _).symm
    _=movingInv p q*(movingU p q*C) := by rw [hR]
    _=C := by rw [←Matrix.mul_assoc,hL,Matrix.one_mul]

private theorem literal_quiet_current_from_curve
    (p : ChartParameters) (y : ℝ) (v : MovingInput) (F : ℝ→M3)
    (h : AnalyticAt ℝ (movingU p) (materialRingPoint y,0))
    (e : (fun s => movingU p (straight (materialRingPoint y,0) v s))=F) :
    lieRate (movingU p) (movingInv p) v (materialRingPoint y,0)=
      baseInverse p.θ 0 0 y*opVelocity F 0 := by
  let q : MovingInput := (materialRingPoint y,0)
  have hd := h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q v) (by simp [straight,q])
  have hD : opVelocity (fun s => movingU p (straight (materialRingPoint y,0) v s)) 0=
      fderiv ℝ (movingU p) q v := hd.deriv
  rw [e] at hD
  change movingInv p q*fderiv ℝ (movingU p) q v=_
  rw [←hD,literal_quiet_inverse_equals_native]

theorem literal_quiet_transverse_compact_currents (p : ChartParameters) (y : ℝ)
    (hd : p.d≠0) (hB : 0<p.S0^2-p.d^2)
    (h : AnalyticAt ℝ (movingU p) (materialRingPoint y,0)) :
    lieRate (movingU p) (movingInv p) (nativeQuietDirection 0 0 1 0) (materialRingPoint y,0)=
      GInv 0 p.θ 0*Kx p.κ p.k p.θ (shearRate p.a p.b)*G 0 p.θ 0 ∧
    lieRate (movingU p) (movingInv p) (nativeQuietDirection 0 1 0 0) (materialRingPoint y,0)=
      GInv 0 p.θ 0*Kz p.k p.θ*G 0 p.θ 0 := by
  obtain ⟨hx,hz⟩ := actual_transverse_currents p.κ p.k p.θ p.S0 p.d p.a p.b 0 0 y hd hB
  constructor
  · rw [literal_quiet_current_from_curve p y _ (fun x => material p.κ p.k p.θ p.S0 p.d p.a p.b 0 0 x y 0) h]
    · exact hx
    · funext x
      rw [quiet_native_straight_at_ring]
      simp only [mul_zero,mul_one,add_zero]
      exact literal_quiet_compact_equals_native_family p 0 x 0 y
  · rw [literal_quiet_current_from_curve p y _ (fun z => material p.κ p.k p.θ p.S0 p.d p.a p.b 0 0 0 y z) h]
    · exact hz
    · funext z
      rw [quiet_native_straight_at_ring]
      simp only [mul_zero,mul_one,add_zero]
      exact literal_quiet_compact_equals_native_family p 0 0 z y

#print axioms literal_quiet_compact_equals_native_family
#print axioms literal_quiet_transverse_compact_currents
end
end SAQG.Sections.Gravity.MaterialGramConnection

