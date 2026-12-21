import Gravity.MaterialNativeLabTangents

/-! Literal quiet angular current throughout the analytic meridian tube,
in the exact moving field's Cartesian/body frame. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1000000

def literalQuietB (p : ChartParameters) (x z : ℝ) : M3 :=
  E (T0 p.κ) (centralSource p ((0,x,z,0),0))*
    G (p.k*axialSource p ((0,x,z,0),0)) p.θ (p.k*axialSource p ((0,x,z,0),0))

theorem literal_quiet_compact_separated (p : ChartParameters) (t x z y : ℝ) :
    movingU p ((t,x,z,y),0) = P0 y*literalQuietB p x z := by
  unfold movingU
  rw [zero_offsets_actual_compact]
  simp [referenceCompact,literalQuietB,cy,cx,cz,centralSource,axialSource,Matrix.mul_assoc]

theorem literal_quiet_inv_body (p : ChartParameters) (t x z y : ℝ) :
    (movingInv p ((t,x,z,y),0)*P0 y)*literalQuietB p x z=1 := by
  rw [Matrix.mul_assoc,← literal_quiet_compact_separated p t x z y]
  exact moving_actual_inverse p ((t,x,z,y),0)

theorem literal_quiet_straight (t x z y a b c d s : ℝ) :
    straight (((t,x,z,y),0):MovingInput) (nativeQuietDirection a b c d) s =
      ((t+s*a,x+s*c,z+s*b,y+s*d),0) := by
  simp [straight,nativeQuietDirection]

theorem literal_quiet_angular_body (p : ChartParameters) (t x z y : ℝ)
    (h : AnalyticAt ℝ (movingU p) ((t,x,z,y),0)) :
    lieRate (movingU p) (movingInv p) (nativeQuietDirection 0 0 0 1) ((t,x,z,y),0)=
      (movingInv p ((t,x,z,y),0)*P0 y)*J y*literalQuietB p x z := by
  let q : MovingInput := ((t,x,z,y),0)
  let e := nativeQuietDirection 0 0 0 1
  let B := literalQuietB p x z
  have hline : (fun s : ℝ => movingU p (straight q e s))=
      fun s => P0 (y+s)*B := by
    funext s
    dsimp only [q,e,B]
    rw [literal_quiet_straight]
    simpa only [mul_zero,add_zero,mul_one] using literal_quiet_compact_separated p t x z (y+s)
  have hd := h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q e) (by simp [straight,q])
  have hshift : HasDerivAt (fun s : ℝ => y+s) 1 0 :=
    (hasDerivAt_id (0:ℝ)).const_add y
  have hs := (actual_path_derivative y).scomp_of_eq 0 hshift (by simp)
  have hu := (hs.mul_const B).deriv
  simp only [Function.comp_apply,one_smul] at hu
  have hD0 : opVelocity (fun s => movingU p (straight q e s)) 0=
      fderiv ℝ (movingU p) q e := hd.deriv
  rw [hline] at hD0
  have hD : fderiv ℝ (movingU p) q e=(E Q y*A*E t3 (-y))*B :=
    hD0.symm.trans hu
  have hJ : E Q y*A*E t3 (-y)=P0 y*J y := by
    have H := actual_left_current y
    rw [(actual_path_derivative y).deriv] at H
    rw [← H,←Matrix.mul_assoc,(actual_inverse y).2,Matrix.one_mul]
  change movingInv p q*fderiv ℝ (movingU p) q e=(movingInv p q*P0 y)*J y*B
  rw [hD,hJ]
  simp only [Matrix.mul_assoc]

#print axioms literal_quiet_compact_separated
#print axioms literal_quiet_angular_body
end
end SAQG.Sections.Gravity.MaterialGramConnection
