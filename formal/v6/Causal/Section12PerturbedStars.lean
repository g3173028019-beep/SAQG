import Causal.Section12TiltedLengthJet
import Causal.ActualFlatClosedStarJets
/-! Actual closed-star three- and four-incidence circuits at an arbitrary
tilted finite step. Strict branch and precise frame orientations are explicit. -/
namespace SAQG.Causal.FacetTransport
open Matrix Filter
open scoped Topology Matrix BigOperators
noncomputable section
set_option maxHeartbeats 520000
private theorem closed_apex_ambient (q : TentVertex→FlatWardVector) (i j : TentVertex) :
    apexGram (fun u v => flatWardSquaredEdge (q u) (q v)) .old i j =
      middleMetricLinear (q i-q .old) (q j-q .old) := by
  let G := middleMetricLinear
  change (G (q .old-q i) (q .old-q i)+G (q .old-q j) (q .old-q j)-G (q i-q j) (q i-q j))/2 =
    G (q i-q .old) (q j-q .old)
  simp only [map_sub,LinearMap.sub_apply]
  rw [middle_metric_symm (q .old) (q i),middle_metric_symm (q .old) (q j),middle_metric_symm (q i) (q j)]
  ring


namespace TiltStep
def chord (D : TiltStep) (t : ℝ) (i : TentVertex) := D.point t i-D.point t .old
def shell (D : TiltStep) (i : Link) (t : ℝ) := D.chord t (.shell i)
def pole (D : TiltStep) (t : ℝ) := D.chord t .new
def frame (D : TiltStep) (c r s : Link) (t : ℝ) :=
  middleAmbientFrame (D.pole t) (D.shell c t) (D.shell r t) (D.shell s t)
theorem sq_initial (D : TiltStep) : D.sq 0=referenceVaried D.table := funext fun i=>funext (D.sq_zero i)
theorem chord_continuous (D : TiltStep) (i : TentVertex) : Continuous (fun t=>D.chord t i) := by
  have F (j : TentVertex) : Continuous (fun t=>D.point t j) := by
    cases j <;> unfold point tiltedWardTip flatWardShell <;> fun_prop
  exact (F i).sub (F .old)
def proj (D : TiltStep) (h i j : Link) (t : ℝ) : ℝ :=
  middleProjectedGram (D.pole t) (D.shell h t) (D.shell i t) (D.shell j t)

def tangent (D : TiltStep) (h : Link) (t : ℝ) : ℝ :=
  middleTangentGram (D.pole t) (D.shell h t)

def gap (D : TiltStep) (h i j : Link) (t : ℝ) : ℝ :=
  middleProjectedGap (D.pole t) (D.shell h t) (D.shell i t) (D.shell j t)

def turn (D : TiltStep) (h i j : Link) (t : ℝ) : ℝ :=
  middleAmbientTurn (D.pole t) (D.shell h t) (D.shell i t) (D.shell j t)

theorem cone_projection_of_actual_flat_sq (D : TiltStep) (h i j : Link) (t : ℝ) :
    coneProjection (apexGram (D.sq t) .old) .new (.shell h) (.shell i) (.shell j)=D.proj h i j t := by
  have H (i j : TentVertex) : apexGram (D.sq t) .old i j=middleMetricLinear (D.chord t i) (D.chord t j) :=
    closed_apex_ambient (D.point t) i j
  unfold proj pole shell
  rw [middle_projected_gram_formula]
  simp only [coneProjection,hingeGramDet,middleTangentGram,H]

private theorem proj_ref (D : TiltStep) (C : ClosedBranchAt D.table)
    (h : ClosedHingeIndex) (i j : Link) :
    D.proj (closedLink h) i j 0=registeredStarGram D.table (closedLink h) i j := by
  have hp := C.1.1.ne'
  have hh := (closed_hinge_denominator_positive _ C h).ne'
  have E := D.cone_projection_of_actual_flat_sq (closedLink h) i j 0
  rw [D.sq_initial] at E
  exact E.symm.trans (two_hinge_projections_agree _ _ _ _ hp hh).symm

private theorem tangent_ref_strict (D : TiltStep)
    (C : ClosedBranchAt D.table) (B : ExteriorBranchAt D.table)
    (h : ClosedHingeIndex) : 0<D.tangent (closedLink h) 0 := by
  let d := D.table
  let s : Bool×Fin 3 := (true,0)
  have E : registeredLocalTangentDet d (.inl h) s=D.tangent (closedLink h) 0 := by
    rw [registeredLocalTangentDet,local_tangent_det_scalar _ (registered_local_hinge_gram_is_symmetric _ _ _)]
    have H (i j : TentVertex) : apexGram (referenceVaried d) .old i j=
        middleMetricLinear (D.chord 0 i) (D.chord 0 j) := by
      have J := closed_apex_ambient (D.point 0) i j
      change apexGram (D.sq 0) .old i j=_ at J
      rw [D.sq_initial] at J
      exact J
    cases h with
    | inl b =>
      change apexGram (referenceVaried d) .old .new .new*
        apexGram (referenceVaried d) .old (.shell (starPole b)) (.shell (starPole b))-
        (apexGram (referenceVaried d) .old .new (.shell (starPole b)))^2=_
      simp only [H,tangent,pole,shell,closedLink,middleTangentGram]
    | inr h =>
      change apexGram (referenceVaried d) .old .new .new*
        apexGram (referenceVaried d) .old (.shell (northEquator h)) (.shell (northEquator h))-
        (apexGram (referenceVaried d) .old .new (.shell (northEquator h)))^2=_
      simp only [H,tangent,pole,shell,closedLink,middleTangentGram]
  rw [← E]
  exact registered_local_tangent_strict d (.inl h) s C B

private theorem proj_cont_near (D : TiltStep) (h i j : Link) (T : D.tangent h 0≠0) :
    ContinuousAt (D.proj h i j) 0 :=
  middle_proj_continuousAt (D.chord_continuous .new) (D.chord_continuous (.shell h))
    (D.chord_continuous (.shell i)) (D.chord_continuous (.shell j)) T

private theorem projection_positive_open (D : TiltStep) (h i : Link)
    (T : D.tangent h 0≠0) (H : 0<D.proj h i i 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0<D.proj h i i t :=
  (D.proj_cont_near h i i T).eventually (eventually_gt_nhds H)

private theorem gap_positive_open (D : TiltStep) (h i j : Link)
    (T : D.tangent h 0≠0) (H : 0<D.gap h i j 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0<D.gap h i j t := by
  have C : ContinuousAt (D.gap h i j) 0 :=
    ((D.proj_cont_near h i j T).pow 2).sub
      ((D.proj_cont_near h i i T).mul (D.proj_cont_near h j j T))
  exact C.eventually (eventually_gt_nhds H)

private theorem tangent_nonzero_open (D : TiltStep) (h : Link)
    (T : D.tangent h 0 ≠ 0) : ∀ᶠ t in 𝓝 (0:ℝ), D.tangent h t ≠ 0 := by
  have C : Continuous (D.tangent h) :=
    middle_tangent_continuous (D.chord_continuous .new) (D.chord_continuous (.shell h))
  exact C.continuousAt.eventually_ne T

private theorem coord_cont {f : ℝ→FlatWardVector} (F : Continuous f) (i : Fin 4) :
    Continuous (fun t => middleAmbientCoord (f t) i) := by
  fin_cases i
  · exact F.fst
  · exact F.snd.fst
  · exact F.snd.snd.fst
  · exact F.snd.snd.snd

theorem frame_det_continuous (D : TiltStep) (c r s : Link) :
    Continuous (fun t => (D.frame c r s t).det) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases j
  · exact coord_cont (D.chord_continuous .new) i
  · exact coord_cont (D.chord_continuous (.shell c)) i
  · exact coord_cont (D.chord_continuous (.shell r)) i
  · exact coord_cont (D.chord_continuous (.shell s)) i

def polarOriented (D : TiltStep) (b : Bool) (t : ℝ) : Prop :=
  let c:=starPole b;let r:=northEquator 0;let s:=northEquator 1;let z:=northEquator 2
  0<(D.frame c r s t).det*(D.frame c s z t).det ∧ 0<(D.frame c r s t).det*(D.frame c z r t).det

def eqOriented (D : TiltStep) (h : Fin 3) (t : ℝ) : Prop :=
  let c:=northEquator h;let x:=otherEquator h true;let y:=otherEquator h false
  let a:=starPole false;let b:=starPole true
  (D.frame c x a t).det*(D.frame c x b t).det<0 ∧ (D.frame c x a t).det*(D.frame c y a t).det<0 ∧
   0<(D.frame c x a t).det*(D.frame c y b t).det

theorem polar_closed_angles_near (D : TiltStep) (C : ClosedBranchAt D.table) (B : ExteriorBranchAt D.table)
    (b : Bool) (sign : D.polarOriented b 0) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      D.turn (starPole b) (northEquator 0) (northEquator 1) t+
      D.turn (starPole b) (northEquator 1) (northEquator 2) t+
      D.turn (starPole b) (northEquator 2) (northEquator 0) t=0 := by
  let c := starPole b
  let r := northEquator 0
  let s := northEquator 1
  let z := northEquator 2
  have T : D.tangent c 0≠0 := (D.tangent_ref_strict C B (.inl b)).ne'
  have E (i j : Link) : D.proj c i j 0=registeredStarGram D.table c i j :=
    D.proj_ref C (.inl b) i j
  obtain ⟨U,V,G⟩ := (C.2 b).2 2
  obtain ⟨_,Z0,_⟩ := (C.2 b).2 0
  have R0 : 0<D.proj c r r 0 := by rw [E]; exact U
  have S0 : 0<D.proj c s s 0 := by rw [E]; exact V
  have Z1 : 0<D.proj c z z 0 := by rw [E]; exact Z0
  have G0 : 0<D.gap c r s 0 := by
    change 0<(D.proj c r s 0)^2-D.proj c r r 0*D.proj c s s 0
    rw [E r s,E r r,E s s]
    exact G
  filter_upwards [D.tangent_nonzero_open c T,D.projection_positive_open c r T R0,
    D.projection_positive_open c s T S0,D.projection_positive_open c z T Z1,
    D.gap_positive_open c r s T G0,
    ((D.frame_det_continuous c r s).mul (D.frame_det_continuous c s z)).continuousAt.eventually (eventually_gt_nhds sign.1),
    ((D.frame_det_continuous c r s).mul (D.frame_det_continuous c z r)).continuousAt.eventually (eventually_gt_nhds sign.2)]
    with t Ct Rt St Zt Gt Ot₁ Ot₂
  exact ambient_closed_three_turns_cancel _ _ _ _ _ Ct Rt St Zt Gt Ot₁ Ot₂

theorem equatorial_closed_angles_near (D : TiltStep) (C : ClosedBranchAt D.table) (B : ExteriorBranchAt D.table)
    (h : Fin 3) (sign : D.eqOriented h 0) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      let c := northEquator h
      let x := otherEquator h true
      let y := otherEquator h false
      let u := starPole false
      let v := starPole true
      D.turn c x u t+D.turn c x v t+(D.turn c y u t+D.turn c y v t)=0 := by
  let c := northEquator h
  let x := otherEquator h true
  let y := otherEquator h false
  let u := starPole false
  let v := starPole true
  have T : D.tangent c 0≠0 := (D.tangent_ref_strict C B (.inr h)).ne'
  have E (i j : Link) : D.proj c i j 0=registeredStarGram D.table c i j :=
    D.proj_ref C (.inr h) i j
  obtain ⟨X0,U0,G0⟩ := (C.1.2 h).2 true false
  obtain ⟨_,V0,_⟩ := (C.1.2 h).2 true true
  obtain ⟨Y0,_,_⟩ := (C.1.2 h).2 false false
  have R0 : 0<D.proj c x x 0 := by rw [E]; exact X0
  have S0 : 0<D.proj c y y 0 := by rw [E]; exact Y0
  have T0 : 0<D.proj c u u 0 := by rw [E]; exact U0
  have U1 : 0<D.proj c v v 0 := by rw [E]; exact V0
  have H0 : 0<D.gap c x u 0 := by
    change 0<(D.proj c x u 0)^2-D.proj c x x 0*D.proj c u u 0
    rw [E x u,E x x,E u u]
    exact G0
  filter_upwards [D.tangent_nonzero_open c T,D.projection_positive_open c x T R0,
    D.projection_positive_open c y T S0,D.projection_positive_open c u T T0,
    D.projection_positive_open c v T U1,D.gap_positive_open c x u T H0,
    ((D.frame_det_continuous c x u).mul (D.frame_det_continuous c x v)).continuousAt.eventually (eventually_lt_nhds sign.1),
    ((D.frame_det_continuous c x u).mul (D.frame_det_continuous c y u)).continuousAt.eventually (eventually_lt_nhds sign.2.1),
    ((D.frame_det_continuous c x u).mul (D.frame_det_continuous c y v)).continuousAt.eventually (eventually_gt_nhds sign.2.2)]
    with t Ct Xt Yt Ut Vt Gt O₁ O₂ O₃
  exact ambient_middle_four_turns_cancel _ _ _ _ _ _ Ct Xt Yt Ut Vt Gt O₁ O₂ O₃

end TiltStep
#print axioms TiltStep.cone_projection_of_actual_flat_sq
#print axioms TiltStep.polar_closed_angles_near
#print axioms TiltStep.equatorial_closed_angles_near
end
end SAQG.Causal.FacetTransport
