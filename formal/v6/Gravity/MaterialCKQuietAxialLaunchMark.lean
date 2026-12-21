import Gravity.MaterialCKJetOrder
import Gravity.MaterialNativeLabTangents

/-! The initial axial Cauchy direction is the actual ordinary z
coordinate velocity. Its two quiet mark readings vanish separately;
this does not follow merely from the vanishing value of the mark. -/
open Filter Set ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialSecondJets

private def quietAxialMarkAzimuthCLM : MovingInput →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ×ℝ)).comp
        (ContinuousLinearMap.fst ℝ Spacetime FieldOffsets)))+
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13=>ℝ) 4).comp
    (ContinuousLinearMap.snd ℝ Spacetime FieldOffsets))

private theorem quietAxialMarkAzimuthDerivative (q v : MovingInput) :
    fderiv ℝ movingAzimuth q v=cy v+v.2 4 := by
  have he : movingAzimuth = quietAxialMarkAzimuthCLM := rfl
  rw [he,quietAxialMarkAzimuthCLM.fderiv]
  rfl

def quietAxialLaunchPosition (t z y : ℝ) : MovingInput := ((t,0,z,y),0)
def quietAxialLaunchRate : MovingInput := ((0,0,1,0),0)
def quietAxialLaunchAngle : MovingInput := ((0,0,0,1),0)

private theorem actual_quiet_axial_equatorial_mark_in_native_coordinates
    (p : ChartParameters) (t z y : ℝ) (v : MovingInput)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1) :
    movingActualMark p (quietAxialLaunchPosition t z y,v) =
      (B p.S0 p.d 0)^2*(cy v+v.2 4)/2-(B p.S0 p.d 0)^2/2 := by
  let q := quietAxialLaunchPosition t z y
  have h : literalMovingHeight p q = 0 := by
    rw [actual_source_height_reduced p q ha hab]
    simp [q,quietAxialLaunchPosition,cx,f,heightOffset]
  unfold movingActualMark actualJetMark
  dsimp only
  rw [quietAxialMarkAzimuthDerivative,show literalMovingHeight p (quietAxialLaunchPosition t z y)=0 from h]
  simp [movingRadius,quietAxialLaunchPosition,cx]

private theorem quietAxialStraightHasDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q v : V) : HasDerivAt (fun r : ℝ => q+r • v) v 0 := by
  simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q

theorem original_actual_quiet_axial_velocity_P_vanishes
    (p : ChartParameters) (t z y : ℝ) (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (M : AnalyticAt ℝ (movingActualMark p)
      (quietAxialLaunchPosition t z y,quietAxialLaunchAngle)) :
    covectorP (movingActualMark p)
      (quietAxialLaunchPosition t z y,quietAxialLaunchAngle) quietAxialLaunchRate=0 := by
  let q := quietAxialLaunchPosition t z y
  let u := quietAxialLaunchAngle
  let w := quietAxialLaunchRate
  have e (r : ℝ) : movingActualMark p (q,u+r • w)=0 := by
    rw [actual_quiet_axial_equatorial_mark_in_native_coordinates p t z y _ ha hab]
    simp [u,w,quietAxialLaunchAngle,quietAxialLaunchRate,cy,Prod.add_def,Prod.smul_def]
  have D := M.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 q).prodMk (quietAxialStraightHasDeriv u w)) (by simp [q,u])
  change HasDerivAt (fun r=>movingActualMark p (q,u+r • w))
    (covectorP (movingActualMark p) (q,u) w) 0 at D
  exact D.unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall e))

theorem original_actual_quiet_axial_velocity_mark_rows_vanish
    (p : ChartParameters) (t z y : ℝ) (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (M : AnalyticAt ℝ (movingActualMark p)
      (quietAxialLaunchPosition t z y,quietAxialLaunchAngle))
    (qs qsy : MovingInput) :
    let j : LowerAngularJet MovingInput :=
      ⟨quietAxialLaunchPosition t z y,quietAxialLaunchAngle,0,qs,qsy⟩
    covectorP (movingActualMark p) (j.q,j.qy) quietAxialLaunchRate=0 ∧
    localJetQ (movingActualMark p) j quietAxialLaunchRate=0 := by
  let q := quietAxialLaunchPosition t z y
  let u := quietAxialLaunchAngle
  let w := quietAxialLaunchRate
  let f := movingActualMark p
  have S : covectorS f (q,u) w=0 := by
    have e (r : ℝ) : f (q+r • w,u)=0 := by
      have qr : q+r • w=quietAxialLaunchPosition t (z+r) y := by
        simp [q,w,quietAxialLaunchRate,quietAxialLaunchPosition,Prod.add_def,Prod.smul_def]
      rw [show f=movingActualMark p from rfl,qr,
        actual_quiet_axial_equatorial_mark_in_native_coordinates p t (z+r) y _ ha hab]
      simp [u,quietAxialLaunchAngle,cy]
    have D := M.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((quietAxialStraightHasDeriv q w).prodMk (hasDerivAt_const 0 u)) (by simp [q,u])
    change HasDerivAt (fun r=>f (q+r • w,u)) (covectorS f (q,u) w) 0 at D
    exact D.unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall e))
  let g := covectorP f
  let Z := fun r : ℝ => (q+r • u,u)
  have ZZ : Z 0=(q,u) := by simp [Z]
  have Zd : HasDerivAt Z (u,0) 0 :=
    (quietAxialStraightHasDeriv q u).prodMk (hasDerivAt_const 0 u)
  have A : AnalyticAt ℝ g (q,u) := by
    let T : ((MovingInput×MovingInput)→L[ℝ]ℝ)→L[ℝ](MovingInput→L[ℝ]ℝ) :=
      (ContinuousLinearMap.compL ℝ MovingInput (MovingInput×MovingInput) ℝ).flip
        (ContinuousLinearMap.inr ℝ MovingInput MovingInput)
    exact (T.analyticAt _).comp M.fderiv
  have K : ∀ᶠ r : ℝ in 𝓝 0, g (Z r) w=0 := by
    have T : Tendsto Z (𝓝 0) (𝓝 (q,u)) := ZZ ▸ Zd.continuousAt.tendsto
    filter_upwards [T.eventually M.eventually_analyticAt] with r a
    have e : Z r=(quietAxialLaunchPosition t z (y+r),u) := by
      simp [Z,q,u,quietAxialLaunchAngle,quietAxialLaunchPosition,Prod.add_def,Prod.smul_def]
    rw [e] at a ⊢
    exact original_actual_quiet_axial_velocity_P_vanishes p t z (y+r) ha hab a
  have Q := (A.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 Zd ZZ.symm).clm_apply
    (hasDerivAt_const 0 w)
  have Q' : HasDerivAt (fun r=>g (Z r) w) ((fderiv ℝ g (q,u) (u,0)) w) 0 := by
    simpa only [Function.comp_apply,map_zero,add_zero] using Q
  have D := Q'.unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq K)
  change g (q,u) w=0 ∧ (covectorS f (q,u) w-(fderiv ℝ g (q,u) (u,0)) w)=0
  exact ⟨original_actual_quiet_axial_velocity_P_vanishes p t z y ha hab M,
    by rw [S,D,sub_zero]⟩

#print axioms original_actual_quiet_axial_velocity_P_vanishes
#print axioms original_actual_quiet_axial_velocity_mark_rows_vanish
end SAQG.Sections.Gravity.MaterialGramConnection

