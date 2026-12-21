import Gravity.MaterialQuietMarkRows
import Gravity.MaterialNativeLabTangents

/-! Mark compatibility of the actual repaired temporal velocity, with
the actual quiet time coordinate carrying no point or angular mark. -/
open Set Filter Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 950000

theorem actual_equator_P_all_coordinate_tangents (p : ChartParameters) (y : ℝ)
    (e : MovingInput) (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (hM : AnalyticAt ℝ (movingActualMark p) (equatorAngularJet y)) :
    covectorP (movingActualMark p) (equatorAngularJet y) e=
      (B p.S0 p.d 0)^2/2*(cy e+e.2 4) := by
  let q := equatorPoint y
  let u : MovingInput := equatorAngleDirection
  let r := cy e+e.2 4
  have hP : HasDerivAt (fun t : ℝ => (q,u+t • e)) (0,e) 0 :=
    (hasDerivAt_const 0 q).prodMk
      (((hasDerivAt_id (0:ℝ)).smul_const e).const_add u |>.congr_deriv (one_smul ℝ e))
  have hMd := hM.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hP
    (by simp [equatorAngularJet,q,u])
  have he : (fun t : ℝ => movingActualMark p (q,u+t • e)) =
      fun t => (B p.S0 p.d 0)^2*(1+t*r)/2-(B p.S0 p.d 0)^2/2 := by
    funext t
    unfold movingActualMark actualJetMark
    dsimp only
    rw [actual_azimuth_derivative,show literalMovingHeight p q=0 from
      equator_literal_moving_height_zero p y ha hab]
    simp [movingRadius,cx,cy,q,u,r,equatorPoint,equatorAngleDirection]
    ring <;> simp
  have hh := ((((hasDerivAt_id (0:ℝ)).mul_const r).const_add 1).const_mul
    ((B p.S0 p.d 0)^2)).div_const 2 |>.sub_const ((B p.S0 p.d 0)^2/2)
  change HasDerivAt (fun t : ℝ => (B p.S0 p.d 0)^2*(1+t*r)/2-(B p.S0 p.d 0)^2/2) _ 0 at hh
  rw [← he] at hh
  have heq := hMd.unique hh
  change covectorP (movingActualMark p) (equatorAngularJet y) e=_ at heq
  rw [heq]
  ring

theorem actual_quiet_time_registration_zero (p : ChartParameters) (y : ℝ)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (hM : ∀ y, AnalyticAt ℝ (movingActualMark p) (equatorAngularJet y)) :
    let e := nativeQuietDirection 1 0 0 0
    (covectorP (movingActualMark p) (equatorAngularJet y) e,
      covectorQ (movingActualMark p) equatorAngularJet y e)=(0,0) := by
  let e := nativeQuietDirection 1 0 0 0
  have hP (b : ℝ) : covectorP (movingActualMark p) (equatorAngularJet b) e=0 := by
    rw [actual_equator_P_all_coordinate_tangents p b e ha hab (hM b)]
    simp [e,nativeQuietDirection,cy]
  have hS : covectorS (movingActualMark p) (equatorAngularJet y) e=0 := by
    let q := equatorPoint y
    let W := equatorAngleDirection
    let line (t : ℝ) := (straight q e t,W)
    have hline : HasDerivAt line (e,0) 0 :=
      (quiet_native_straight_deriv q e).prodMk (hasDerivAt_const 0 W)
    have hd := (hM y).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
      (by simp [line,straight,q,equatorAngularJet,W])
    have he : (movingActualMark p ∘ line)=fun _ => 0 := by
      funext t
      unfold line q equatorPoint
      change movingActualMark p (straight (materialRingPoint y,0) (nativeQuietDirection 1 0 0 0) t,W)=0
      rw [quiet_native_straight_at_ring]
      unfold movingActualMark actualJetMark
      dsimp only
      rw [actual_azimuth_derivative,actual_source_height_reduced _ _ ha hab]
      simp [movingRadius,cx,cy,W,equatorAngleDirection,f,heightOffset]
    rw [he] at hd
    exact hd.unique (hasDerivAt_const 0 (0:ℝ))
  have hz : AnalyticAt ℝ equatorAngularJet y := by
    have hq : AnalyticAt ℝ equatorPoint y :=
      (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).prod
        analyticAt_const
    exact hq.prod analyticAt_const
  have hD := differential_angular_covector (movingActualMark p) equatorAngularJet y (hM y) hz
  let ev : (MovingInput→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) e
  have hef := ev.hasFDerivAt.comp_hasDerivAt y hD.hasDerivAt
  have hc : (fun b => covectorP (movingActualMark p) (equatorAngularJet b) e)=fun _ => 0 :=
    funext hP
  change HasDerivAt (fun b => covectorP (movingActualMark p) (equatorAngularJet b) e)
    (deriv (fun b => covectorP (movingActualMark p) (equatorAngularJet b)) y e) y at hef
  rw [hc] at hef
  have hzero := hef.unique (hasDerivAt_const y (0:ℝ))
  apply Prod.ext
  · exact hP y
  · change covectorS (movingActualMark p) (equatorAngularJet y) e-
      deriv (fun b => covectorP (movingActualMark p) (equatorAngularJet b)) y e=0
    rw [hS,hzero,sub_zero]

#print axioms actual_equator_P_all_coordinate_tangents
#print axioms actual_quiet_time_registration_zero
end
end SAQG.Sections.Gravity.MaterialGramConnection

