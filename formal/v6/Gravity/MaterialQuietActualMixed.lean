import Gravity.MaterialQuietActualAngular
import Gravity.MaterialQuietCompactMixed

/-! The genuine ambient covariant mixed x/y and z/y compact second forms. -/
open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1050000

theorem actual_quiet_spatial_angular_compact_second
    (p : ChartParameters) (t x z y dz dx : ℝ)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) ((t,x,z,y),0)) :
    let q : MovingInput := ((t,x,z,y),0)
    let u := nativeQuietDirection 0 dz dx 0
    let v := nativeQuietDirection 0 0 0 1
    (secondForm (movingLaboratory p) (movingU p) (movingInv p) u v q).2 =
      (-1/2:ℝ) • bracket (lieRate (movingU p) (movingInv p) u q)
        (lieRate (movingU p) (movingInv p) v q) := by
  dsimp only
  let q : MovingInput := ((t,x,z,y),0)
  let u := nativeQuietDirection 0 dz dx 0
  let v := nativeQuietDirection 0 0 0 1
  let L := straight q u
  let U := movingU p
  let I := movingInv p
  let Y := lieRate U I v
  let B (s : ℝ) := P0Inverse y*U (L s)
  let C (s : ℝ) := I (L s)*P0 y
  have hL : L 0=q := by simp [L,straight]
  have hU := h.compact.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q u) hL.symm
  have hI := h.inverse.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q u) hL.symm
  have hB : HasDerivAt B (P0Inverse y*fderiv ℝ U q u) 0 := hU.const_mul _
  have hC : HasDerivAt C (fderiv ℝ I q u*P0 y) 0 := hI.mul_const _
  have hBC (s : ℝ) : C s*B s=1 := by
    dsimp only [B,C,U,I]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (P0 y) (P0Inverse y),(actual_inverse y).2,
      Matrix.one_mul,moving_actual_inverse]
  have h0X : C 0*(P0Inverse y*fderiv ℝ U q u)=lieRate U I u q := by
    change (I (L 0)*P0 y)*(P0Inverse y*fderiv ℝ U q u)=I q*fderiv ℝ U q u
    rw [hL,Matrix.mul_assoc,← Matrix.mul_assoc (P0 y),(actual_inverse y).2,Matrix.one_mul]
  have hE (s : ℝ) (hs : AnalyticAt ℝ U (L s)) : Y (L s)=C s*J y*B s := by
    have hL' : L s=((t,x+s*dx,z+s*dz,y),0) := by
      simpa only [mul_zero,add_zero] using literal_quiet_straight t x z y 0 dz dx 0 s
    have hB' : B s=literalQuietB p (x+s*dx) (z+s*dz) := by
      unfold B
      change P0Inverse y*movingU p (L s)=_
      rw [hL',literal_quiet_compact_separated,← Matrix.mul_assoc,(actual_inverse y).1,Matrix.one_mul]
    rw [hB']
    change lieRate U I v (L s)= (I (L s)*P0 y)*J y*_
    rw [hL'] at hs ⊢
    exact literal_quiet_angular_body p t (x+s*dx) (z+s*dz) y hs
  have hY0 : Y q=C 0*J y*B 0 := by
    have H := hE 0 (by rw [hL]; exact h.compact)
    rw [hL] at H
    exact H
  have hYa := lieRate_analytic h.compact h.inverse v
  have hYd := hYa.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q u) hL.symm
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, AnalyticAt ℝ U (L s) := by
    have ht := (quiet_native_straight_deriv q u).continuousAt.tendsto
    rw [show straight q u 0=q from hL] at ht
    exact ht.eventually h.compact.eventually_analyticAt
  have hg : (fun s : ℝ => Y (L s))=ᶠ[𝓝 0] fun s => C s*J y*B s :=
    hnear.mono hE
  have hD : fderiv ℝ Y q u=deriv (fun s => C s*J y*B s) 0 := by
    exact hYd.deriv.symm.trans hg.deriv_eq
  change compactCovRate (lieRate U I u q) (Y q) (fderiv ℝ Y q u)=
    (-1/2:ℝ) • bracket (lieRate U I u q) (Y q)
  rw [←h0X,hY0,hD]
  exact actual_compact_mixed_covariant_response B C (J y)
    (P0Inverse y*fderiv ℝ U q u) (fderiv ℝ I q u*P0 y) 0 hB hC
    (Eventually.of_forall hBC) (mul_eq_one_comm.mp (hBC 0))

#print axioms actual_quiet_spatial_angular_compact_second
end
end SAQG.Sections.Gravity.MaterialGramConnection
