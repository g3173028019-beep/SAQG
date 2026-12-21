import CK.ActualRegisteredCauchySplice
import Mathlib.Analysis.Calculus.FDeriv.Add
/-! At the temporal Cauchy splice the ordinary spacetime rate is an
affine chart gauge. The actual laboratory, compact field, and marked
functional are unchanged under the compensating time-offset shift. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024

def timeSpacetimeRate : Spacetime := (1,0,0,0)
def timeOffsetAnchor (p : ChartParameters) : FieldOffsets :=
  Pi.single 0 (Real.cosh p.η)+Pi.single 1 (Real.sinh p.η)
def timeLaunchGauge (p : ChartParameters) : MovingInput := (timeSpacetimeRate,-timeOffsetAnchor p)

private theorem time_gauge_ct (p : ChartParameters) (q : MovingInput) (r : ℝ) :
    ct (q+r • timeLaunchGauge p)=ct q+r := by simp [timeLaunchGauge,timeSpacetimeRate,ct]

private theorem time_gauge_cx (p : ChartParameters) (q : MovingInput) (r : ℝ) :
    cx (q+r • timeLaunchGauge p)=cx q := by simp [timeLaunchGauge,timeSpacetimeRate,cx]

private theorem time_gauge_cz (p : ChartParameters) (q : MovingInput) (r : ℝ) :
    cz (q+r • timeLaunchGauge p)=cz q := by simp [timeLaunchGauge,timeSpacetimeRate,cz]

private theorem time_gauge_cy (p : ChartParameters) (q : MovingInput) (r : ℝ) :
    cy (q+r • timeLaunchGauge p)=cy q := by simp [timeLaunchGauge,timeSpacetimeRate,cy]

private theorem time_gauge_offset_zero (p : ChartParameters) (q : MovingInput) (r : ℝ) :
    (q+r • timeLaunchGauge p).2 0=q.2 0-r*Real.cosh p.η := by
  change q.2 0+r * -(timeOffsetAnchor p 0)=_
  simp [timeOffsetAnchor,Pi.single_eq_same,sub_eq_add_neg]

private theorem time_gauge_offset_one (p : ChartParameters) (q : MovingInput) (r : ℝ) :
    (q+r • timeLaunchGauge p).2 1=q.2 1-r*Real.sinh p.η := by
  change q.2 1+r * -(timeOffsetAnchor p 1)=_
  simp [timeOffsetAnchor,Pi.single_eq_same,sub_eq_add_neg]

private theorem time_gauge_other_offset (p : ChartParameters) (q : MovingInput) (r : ℝ)
    (i : Fin 13) (i0 : i≠0) (i1 : i≠1) :
    (q+r • timeLaunchGauge p).2 i=q.2 i := by
  change q.2 i+r * -(timeOffsetAnchor p i)=_
  simp [timeOffsetAnchor,Pi.single_eq_of_ne i0,Pi.single_eq_of_ne i1]

private theorem time_gauge_T (p : ChartParameters) (q : MovingInput) (r : ℝ) :
    tSource p (q+r • timeLaunchGauge p)+(q+r • timeLaunchGauge p).2 0=tSource p q+q.2 0 := by
  unfold tSource; rw [time_gauge_ct,time_gauge_cx,time_gauge_cz,time_gauge_offset_zero]; ring

private theorem time_gauge_arc (p : ChartParameters) (q : MovingInput) (r : ℝ) :
    arcSource p (q+r • timeLaunchGauge p)+(q+r • timeLaunchGauge p).2 1=arcSource p q+q.2 1 := by
  unfold arcSource; rw [time_gauge_ct,time_gauge_cx,time_gauge_cz,time_gauge_offset_one]; ring

private theorem time_gauge_R (p : ChartParameters) (q : MovingInput) (r : ℝ) :
    movingRadius p (q+r • timeLaunchGauge p)=movingRadius p q := by
  unfold movingRadius
  rw [time_gauge_cx,time_gauge_other_offset _ _ _ _ (by decide) (by decide)]

private theorem time_gauge_angle (p : ChartParameters) (q : MovingInput) (r : ℝ) :
    movingAzimuth (q+r • timeLaunchGauge p)=movingAzimuth q := by
  unfold movingAzimuth
  rw [time_gauge_cy,time_gauge_other_offset _ _ _ _ (by decide) (by decide)]

private theorem time_gauge_Central (p : ChartParameters) (q : MovingInput) (r : ℝ) :
    centralSource p (q+r • timeLaunchGauge p)+(q+r • timeLaunchGauge p).2 9=centralSource p q+q.2 9 := by
  unfold centralSource
  rw [time_gauge_cx,time_gauge_other_offset _ _ _ _ (by decide) (by decide)]

private theorem time_gauge_axial (p : ChartParameters) (q : MovingInput) (r : ℝ) :
    axialSource p (q+r • timeLaunchGauge p)+(q+r • timeLaunchGauge p).2 10=axialSource p q+q.2 10 := by
  unfold axialSource
  rw [time_gauge_cx,time_gauge_cz,time_gauge_other_offset _ _ _ _ (by decide) (by decide)]

private theorem time_gauge_off (p : ChartParameters) (q : MovingInput) (r : ℝ) :
    offOffset (q+r • timeLaunchGauge p)=offOffset q := by
  unfold offOffset
  rw [time_gauge_other_offset _ _ _ 5 (by decide) (by decide),time_gauge_other_offset _ _ _ 6 (by decide) (by decide),
    time_gauge_other_offset _ _ _ 7 (by decide) (by decide),time_gauge_other_offset _ _ _ 8 (by decide) (by decide)]

theorem original_temporal_launch_gauge_actual_fields
    (p : ChartParameters) (q : MovingInput) (r : ℝ) :
    movingLaboratory p (q+r • timeLaunchGauge p)=movingLaboratory p q ∧
    movingU p (q+r • timeLaunchGauge p)=movingU p q ∧
    movingInv p (q+r • timeLaunchGauge p)=movingInv p q ∧
    literalMovingHeight p (q+r • timeLaunchGauge p)=literalMovingHeight p q := by
  let q' := q+r • timeLaunchGauge p
  have T:=time_gauge_T p q r
  have A:=time_gauge_arc p q r
  have Z:=time_gauge_Central p q r
  have z:=time_gauge_axial p q r
  have O:=time_gauge_off p q r
  have Y:=time_gauge_cy p q r
  have h (i : Fin 13) (i0 : i≠0) (i1 : i≠1) := time_gauge_other_offset p q r i i0 i1
  refine ⟨?_,?_,?_,?_⟩
  · change ![tSource p q'+q'.2 0,(1+q'.2 2)*Real.cos (arcSource p q'+q'.2 1),
      2+(1+q'.2 2)*Real.sin (arcSource p q'+q'.2 1),
      movingRadius p q'*Real.cos (movingAzimuth q'),movingRadius p q'*Real.sin (movingAzimuth q')]=_
    rw [T,A,h 2 (by decide) (by decide),time_gauge_R,time_gauge_angle]
    rfl
  · change movingRegisteredCompact p.κ p.k (cy q') (offOffset q') (centralSource p q'+q'.2 9)
      (axialSource p q'+q'.2 10) (p.θ+q'.2 11) (q'.2 12)=_
    rw [Y,O,Z,z,h 11 (by decide) (by decide),h 12 (by decide) (by decide)]
    rfl
  · unfold movingInv
    rw [Y,O,Z,z,h 11 (by decide) (by decide),h 12 (by decide) (by decide)]
  · unfold literalMovingHeight
    dsimp only
    rw [T,A,Z,z,h 11 (by decide) (by decide),h 12 (by decide) (by decide)]

attribute [local irreducible] movingU movingInv movingAzimuth movingRadius literalMovingHeight

private theorem time_gauge_directional_derivative
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A→B) (x g : A)
    (H : DifferentiableAt ℝ f x) (E : ∀ r : ℝ,f (x+r • g)=f x) :
    fderiv ℝ f x g=0 := by
  have L : HasDerivAt (fun r : ℝ=>x+r • g) g 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const g).const_add x
  have D:=H.hasFDerivAt.comp_hasDerivAt_of_eq 0 L (by simp)
  have K : (fun r : ℝ=>f (x+r • g))=(fun _ : ℝ=>f x):=funext E
  change HasDerivAt (fun r : ℝ=>f (x+r • g)) (fderiv ℝ f x g) 0 at D
  rw [K] at D
  exact D.unique (hasDerivAt_const 0 (f x))

private theorem time_pos_mark_invariant (p : ChartParameters) (q v : MovingInput) (r : ℝ) :
    movingActualMark p (q+r • timeLaunchGauge p,v)=movingActualMark p (q,v) := by
  let T:=r • timeLaunchGauge p
  obtain ⟨_,_,I,H⟩:=original_temporal_launch_gauge_actual_fields p q r
  have Ueq : (fun x : MovingInput=>movingU p (x+T))=movingU p :=
    funext (fun z=>(original_temporal_launch_gauge_actual_fields p z r).2.1)
  have Aeq : (fun x : MovingInput=>movingAzimuth (x+T))=movingAzimuth :=
    funext (fun z=>time_gauge_angle p z r)
  have U : fderiv ℝ (movingU p) (q+T)=fderiv ℝ (movingU p) q := by
    have D := fderiv_comp_add_right (𝕜:=ℝ) (f:=movingU p) (x:=q) T
    rw [Ueq] at D
    exact D.symm
  have A : fderiv ℝ movingAzimuth (q+T)=fderiv ℝ movingAzimuth q := by
    have D := fderiv_comp_add_right (𝕜:=ℝ) (f:=movingAzimuth) (x:=q) T
    rw [Aeq] at D
    exact D.symm
  have R := time_gauge_R p q r
  change movingRadius p (q+T)=movingRadius p q at R
  change literalMovingHeight p (q+T)=literalMovingHeight p q at H
  change movingInv p (q+T)=movingInv p q at I
  change movingActualMark p (q+T,v)=_
  unfold movingActualMark actualJetMark lieRate directionalRate
  dsimp only
  rw [R,H,I,U,A]

private theorem time_ang_mark_invariant (p : ChartParameters) (q v : MovingInput) (r : ℝ)
    (U : DifferentiableAt ℝ (movingU p) q) :
    movingActualMark p (q,v+r • timeLaunchGauge p)=movingActualMark p (q,v) := by
  have E : fderiv ℝ (movingU p) q (timeLaunchGauge p)=0 :=
    time_gauge_directional_derivative _ _ _ U (fun t=>(original_temporal_launch_gauge_actual_fields p q t).2.1)
  have A : fderiv ℝ movingAzimuth q (timeLaunchGauge p)=0 := by
    rw [actual_azimuth_derivative]
    simp [cy,timeLaunchGauge,timeSpacetimeRate,timeOffsetAnchor]
  unfold movingActualMark actualJetMark lieRate directionalRate
  dsimp only
  have EV : fderiv ℝ (movingU p) q (v+r • timeLaunchGauge p)=fderiv ℝ (movingU p) q v := by
    rw [map_add,map_smul,E,smul_zero,add_zero]
  have AV : fderiv ℝ movingAzimuth q (v+r • timeLaunchGauge p)=fderiv ℝ movingAzimuth q v := by
    rw [map_add,map_smul,A,smul_zero,add_zero]
  rw [EV,AV]

theorem original_temporal_launch_gauge_mark_rows_vanish
    (p : ChartParameters) (j : LowerAngularJet MovingInput)
    (H : AnalyticAt ℝ (movingActualMark p) (j.q,j.qy))
    (U : AnalyticAt ℝ (movingU p) j.q) :
    covectorP (movingActualMark p) (j.q,j.qy) (timeLaunchGauge p)=0 ∧
    localJetQ (movingActualMark p) j (timeLaunchGauge p)=0 := by
  let M:=movingActualMark p
  let G:=timeLaunchGauge p
  have p_zero (w : MovingInput×MovingInput) (Hm : DifferentiableAt ℝ M w)
      (Hu : DifferentiableAt ℝ (movingU p) w.1) : covectorP M w G=0 :=
    time_gauge_directional_derivative M w (0,G) Hm (by
      intro t
      change movingActualMark p (w.1+ t • (0:MovingInput),w.2+t • G)=movingActualMark p w
      rw [smul_zero,add_zero]
      exact time_ang_mark_invariant p w.1 w.2 t Hu)
  have S : covectorS M (j.q,j.qy) G=0 :=
    time_gauge_directional_derivative M (j.q,j.qy) (G,0) H.differentiableAt (by
      intro t
      change movingActualMark p (j.q+t • G,j.qy+t • (0:MovingInput))=_
      rw [smul_zero,add_zero]
      exact time_pos_mark_invariant p j.q j.qy t)
  have E : (fun w=>covectorP M w G)=ᶠ[𝓝 (j.q,j.qy)]fun _=>0 := by
    have K : ∀ᶠ w : MovingInput×MovingInput in 𝓝 (j.q,j.qy),AnalyticAt ℝ (movingU p) w.1 :=
      continuous_fst.continuousAt.tendsto.eventually U.eventually_analyticAt
    filter_upwards [H.eventually_analyticAt,K] with w hW hU
    exact p_zero w hW.differentiableAt hU.differentiableAt
  let C : ((MovingInput×MovingInput)→L[ℝ]ℝ)→L[ℝ](MovingInput→L[ℝ]ℝ) :=
    (ContinuousLinearMap.compL ℝ MovingInput (MovingInput×MovingInput) ℝ).flip
      (ContinuousLinearMap.inr ℝ MovingInput MovingInput)
  have D : DifferentiableAt ℝ (covectorP M) (j.q,j.qy):=((C.analyticAt _).comp H.fderiv).differentiableAt
  let L:=ContinuousLinearMap.apply ℝ ℝ G
  have F := (L.hasFDerivAt.comp (j.q,j.qy) D.hasFDerivAt).fderiv
  have R : fderiv ℝ (fun w=>covectorP M w G) (j.q,j.qy) (j.qy,j.qyy)=
      fderiv ℝ (covectorP M) (j.q,j.qy) (j.qy,j.qyy) G :=
    congrArg (fun W : (MovingInput×MovingInput)→L[ℝ]ℝ=>W (j.qy,j.qyy)) F
  have R0 : fderiv ℝ (covectorP M) (j.q,j.qy) (j.qy,j.qyy) G=0 := by
    rw [←R,E.fderiv_eq (𝕜:=ℝ),fderiv_const_apply]; rfl
  refine ⟨p_zero _ H.differentiableAt U.differentiableAt,?_⟩
  change covectorS M (j.q,j.qy) G-fderiv ℝ (covectorP M) (j.q,j.qy) (j.qy,j.qyy) G=0
  rw [S,R0,sub_zero]

theorem original_temporal_launch_gauge_preserves_actual_mark_rows
    (p : ChartParameters) (j : LowerAngularJet MovingInput) (v : FieldOffsets)
    (H : AnalyticAt ℝ (movingActualMark p) (j.q,j.qy))
    (U : AnalyticAt ℝ (movingU p) j.q) :
    let z : MovingInput := (timeSpacetimeRate,v-timeOffsetAnchor p)
    covectorP (movingActualMark p) (j.q,j.qy) z=covectorP (movingActualMark p) (j.q,j.qy) (offsetDirection v) ∧
    localJetQ (movingActualMark p) j z=localJetQ (movingActualMark p) j (offsetDirection v) := by
  intro z
  have G : z=offsetDirection v+timeLaunchGauge p := by
    apply Prod.ext
    · simp [z,offsetDirection,timeLaunchGauge]
    · rfl
  obtain ⟨P,Q⟩:=original_temporal_launch_gauge_mark_rows_vanish p j H U
  rw [G,map_add,map_add,P,Q,add_zero,add_zero]; exact ⟨rfl,rfl⟩

theorem original_temporal_launch_gauge_has_zero_target_velocity
    (p : ChartParameters) (q : MovingInput)
    (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) :
    actualChartVelocity p q (timeLaunchGauge p)=0 := by
  apply Prod.ext
  · funext i
    exact time_gauge_directional_derivative (fun z=>movingLaboratory p z i) q (timeLaunchGauge p)
      (A.lab i).differentiableAt (fun r=>congrFun (original_temporal_launch_gauge_actual_fields p q r).1 i)
  · have U := time_gauge_directional_derivative (movingU p) q (timeLaunchGauge p) A.compact.differentiableAt
      (fun r=>(original_temporal_launch_gauge_actual_fields p q r).2.1)
    change movingInv p q * fderiv ℝ (movingU p) q (timeLaunchGauge p)=0
    exact (congrArg (fun x : M3=>movingInv p q*x) U).trans (mul_zero _)

theorem original_temporal_offset_anchor_equals_true_decoder
    (p : ChartParameters) (q : MovingInput)
    (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (D : (offsetDecodedMatrix p q).det≠0) :
    nativeStageRateAnchor p q timeSpacetimeRate=timeOffsetAnchor p := by
  have eq : offsetDirection (timeOffsetAnchor p)+timeLaunchGauge p=(timeSpacetimeRate,0) := by
    apply Prod.ext
    · exact zero_add _
    · exact add_neg_cancel _
  have S := targetVelocity_add (movingLaboratory p) (movingU p) (movingInv p)
    (offsetDirection (timeOffsetAnchor p)) (timeLaunchGauge p) q
  change actualChartVelocity p q (offsetDirection (timeOffsetAnchor p)+timeLaunchGauge p)=
    actualChartVelocity p q (offsetDirection (timeOffsetAnchor p))+actualChartVelocity p q (timeLaunchGauge p) at S
  rw [eq,original_temporal_launch_gauge_has_zero_target_velocity p q A,add_zero] at S
  have E : actualChartVelocity p q (offsetDirection (nativeStageRateAnchor p q timeSpacetimeRate))=
      actualChartVelocity p q (timeSpacetimeRate,0) :=
    decoded_offset_lift_surjective p q _ A.compact (actual_moving_body_tangent p q _ A.compact) D
  have O : offsetTangentLinear p q (nativeStageRateAnchor p q timeSpacetimeRate)=
      offsetTangentLinear p q (timeOffsetAnchor p) := E.trans S
  have T : offsetDecodedMatrix p q *ᵥ nativeStageRateAnchor p q timeSpacetimeRate=
      offsetDecodedMatrix p q *ᵥ timeOffsetAnchor p := by
    rw [offsetDecodedMatrix_eval,offsetDecodedMatrix_eval,O]
  exact (Matrix.mulVec_injective_iff_isUnit.mpr
    ((offsetDecodedMatrix p q).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr D))) T

theorem original_temporal_native_Cauchy_splice_preserves_both_mark_rows
    (p : ChartParameters) (j : LowerAngularJet MovingInput) (v : FieldOffsets)
    (H : AnalyticAt ℝ (movingActualMark p) (j.q,j.qy))
    (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.q)
    (D : (offsetDecodedMatrix p j.q).det≠0) :
    let z:=nativeOrdinaryLaunchVelocity p j.q timeSpacetimeRate v
    covectorP (movingActualMark p) (j.q,j.qy) z=covectorP (movingActualMark p) (j.q,j.qy) (offsetDirection v) ∧
    localJetQ (movingActualMark p) j z=localJetQ (movingActualMark p) j (offsetDirection v) := by
  intro z
  have K : z=(timeSpacetimeRate,v-timeOffsetAnchor p) := by
    unfold z nativeOrdinaryLaunchVelocity
    rw [original_temporal_offset_anchor_equals_true_decoder p j.q A D]
  rw [K]
  exact original_temporal_launch_gauge_preserves_actual_mark_rows p j v H A.compact

#print axioms original_temporal_launch_gauge_actual_fields
#print axioms original_temporal_launch_gauge_mark_rows_vanish
#print axioms original_temporal_launch_gauge_preserves_actual_mark_rows
#print axioms original_temporal_launch_gauge_has_zero_target_velocity
#print axioms original_temporal_offset_anchor_equals_true_decoder
#print axioms original_temporal_native_Cauchy_splice_preserves_both_mark_rows
end
end SAQG.Sections.Gravity.MaterialExterior
