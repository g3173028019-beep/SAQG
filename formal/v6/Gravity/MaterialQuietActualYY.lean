import Gravity.MaterialQuietActualAngular
import Quantum.MaterialExtrinsic

/-! The actual ambient yy compact second form of the quiet source. -/
open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic (actual_J_angular_derivative)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1050000

private theorem literal_quiet_body_inv_indep_y (p : ChartParameters) (t x z a b : ℝ) :
    movingInv p ((t,x,z,a),0)*P0 a=movingInv p ((t,x,z,b),0)*P0 b := by
  let C := movingInv p ((t,x,z,a),0)*P0 a
  let D := movingInv p ((t,x,z,b),0)*P0 b
  let B := literalQuietB p x z
  have hC : C*B=1 := literal_quiet_inv_body p t x z a
  have hD : B*D=1 := mul_eq_one_comm.mp (literal_quiet_inv_body p t x z b)
  calc
    C=C*1 := (Matrix.mul_one _).symm
    _=C*(B*D) := by rw [hD]
    _=D := by rw [←Matrix.mul_assoc,hC,Matrix.one_mul]

theorem actual_quiet_angular_squared_compact_second
    (p : ChartParameters) (t x z y : ℝ)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) ((t,x,z,y),0)) :
    let q : MovingInput := ((t,x,z,y),0)
    let v := nativeQuietDirection 0 0 0 1
    (secondForm (movingLaboratory p) (movingU p) (movingInv p) v v q).2=
      (movingInv p q*P0 y)*bracket t3 (J y)*literalQuietB p x z := by
  dsimp only
  let q : MovingInput := ((t,x,z,y),0)
  let v := nativeQuietDirection 0 0 0 1
  let L := straight q v
  let U := movingU p
  let I := movingInv p
  let Y := lieRate U I v
  let C := I q*P0 y
  let B := literalQuietB p x z
  have hL : L 0=q := by simp [L,straight]
  have hY := (lieRate_analytic hF.compact hF.inverse v).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (quiet_native_straight_deriv q v) hL.symm
  have hJ : HasDerivAt (fun s : ℝ => y+s) 1 0 := (hasDerivAt_id (0:ℝ)).const_add y
  have hJd := (actual_J_angular_derivative y).scomp_of_eq 0 hJ (by simp)
  have hCd := ((hJd.const_mul C).mul_const B).deriv
  simp only [Function.comp_apply,one_smul] at hCd
  have hN : ∀ᶠ s : ℝ in 𝓝 0, AnalyticAt ℝ U (L s) := by
    have ht := (quiet_native_straight_deriv q v).continuousAt.tendsto
    rw [show straight q v 0=q from hL] at ht
    exact ht.eventually hF.compact.eventually_analyticAt
  have hE : (fun s : ℝ => Y (L s))=ᶠ[𝓝 0] fun s => C*J (y+s)*B := by
    filter_upwards [hN] with s hs
    have hl : L s=((t,x,z,y+s),0) := by
      simpa only [mul_zero,add_zero,mul_one] using literal_quiet_straight t x z y 0 0 0 1 s
    change lieRate U I v (L s)=C*J (y+s)*B
    rw [hl] at hs ⊢
    rw [literal_quiet_angular_body p t x z (y+s) hs, literal_quiet_body_inv_indep_y p t x z (y+s) y]
  have hd : fderiv ℝ Y q v=C*bracket t3 (J y)*B :=
    hY.deriv.symm.trans (hE.deriv_eq.trans hCd)
  change compactCovRate (Y q) (Y q) (fderiv ℝ Y q v)=_
  rw [hd]
  simp [compactCovRate,bracket,C,B,I,q]

#print axioms actual_quiet_angular_squared_compact_second
end
end SAQG.Sections.Gravity.MaterialGramConnection

