import CK.TemporalLaunchGauge
import Gravity.MaterialCKQuietTimeMarkShift
/-! True temporal registration vanishes on the full quiet chart, not merely on the equator. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024

private theorem quiet_temporal_directional_derivative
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

private theorem quiet_temporal_scale (r : ℝ) :
    r • nativeQuietDirection 1 0 0 0=quietTimeWidthShift r 0 := by
  simp [nativeQuietDirection,quietTimeWidthShift]

private theorem quiet_temporal_pos_mark_invariant (p : ChartParameters) (q v : MovingInput) (r : ℝ)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1) :
    movingActualMark p (q+r • nativeQuietDirection 1 0 0 0,v)=movingActualMark p (q,v) := by
  rw [quiet_temporal_scale]
  exact actual_quiet_time_width_mark_invariant p r 0 q v ha hab

private theorem quiet_temporal_ang_mark_invariant (p : ChartParameters) (q v : MovingInput) (r : ℝ)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (U : DifferentiableAt ℝ (movingU p) q) :
    movingActualMark p (q,v+r • nativeQuietDirection 1 0 0 0)=movingActualMark p (q,v) := by
  have E : fderiv ℝ (movingU p) q (nativeQuietDirection 1 0 0 0)=0 :=
    quiet_temporal_directional_derivative _ _ _ U (fun t=>by rw [quiet_temporal_scale]; exact (actual_quiet_time_width_shift_preserves_mark_inputs p t 0 q ha hab).2.2.2.1)
  have A : fderiv ℝ movingAzimuth q (nativeQuietDirection 1 0 0 0)=0 := by
    rw [actual_azimuth_derivative]
    simp [cy,nativeQuietDirection]
  unfold movingActualMark actualJetMark lieRate directionalRate
  dsimp only
  have EV : fderiv ℝ (movingU p) q (v+r • nativeQuietDirection 1 0 0 0)=fderiv ℝ (movingU p) q v := by
    rw [map_add,map_smul,E,smul_zero,add_zero]
  have AV : fderiv ℝ movingAzimuth q (v+r • nativeQuietDirection 1 0 0 0)=fderiv ℝ movingAzimuth q v := by
    rw [map_add,map_smul,A,smul_zero,add_zero]
  rw [EV,AV]

theorem original_actual_quiet_temporal_direction_mark_rows_vanish
    (p : ChartParameters) (j : LowerAngularJet MovingInput)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (H : AnalyticAt ℝ (movingActualMark p) (j.q,j.qy))
    (U : AnalyticAt ℝ (movingU p) j.q) :
    covectorP (movingActualMark p) (j.q,j.qy) (nativeQuietDirection 1 0 0 0)=0 ∧
    localJetQ (movingActualMark p) j (nativeQuietDirection 1 0 0 0)=0 := by
  let M:=movingActualMark p
  let G:=nativeQuietDirection 1 0 0 0
  have p_zero (w : MovingInput×MovingInput) (Hm : DifferentiableAt ℝ M w)
      (Hu : DifferentiableAt ℝ (movingU p) w.1) : covectorP M w G=0 :=
    quiet_temporal_directional_derivative M w (0,G) Hm (by
      intro t
      change movingActualMark p (w.1+ t • (0:MovingInput),w.2+t • G)=movingActualMark p w
      rw [smul_zero,add_zero]
      exact quiet_temporal_ang_mark_invariant p w.1 w.2 t ha hab Hu)
  have S : covectorS M (j.q,j.qy) G=0 :=
    quiet_temporal_directional_derivative M (j.q,j.qy) (G,0) H.differentiableAt (by
      intro t
      change movingActualMark p (j.q+t • G,j.qy+t • (0:MovingInput))=_
      rw [smul_zero,add_zero]
      exact quiet_temporal_pos_mark_invariant p j.q j.qy t ha hab)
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

#print axioms original_actual_quiet_temporal_direction_mark_rows_vanish
end
end SAQG.Sections.Gravity.MaterialExterior
