import CK.ActualSequentialMetricTrace
import Gravity.MaterialAnalyticConnectionDecode
/-! The actual mark differential and second normal derivative on a
native analytic history, with the literal mixed angular derivative of
the decoded connection. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

def actualHistoryMark (p : ChartParameters) (X : TX P→MovingInput) (y : TX P) (q : TX P) : ℝ :=
  movingActualMark p (X q,readPartial X y q)

def actualHistoryAngularLower (X : TX P→MovingInput) (y s : TX P) (q : TX P) : LowerAngularJet MovingInput :=
  ⟨X q,readPartial X y q,readPartial (readPartial X y) y q,
    readPartial X s q,readPartial (readPartial X s) y q⟩

def actualCoordinateCovariantAccel (p : ChartParameters) (X : TX P→MovingInput) (s : TX P) (q : TX P) : MovingInput :=
  readPartial (readPartial X s) s q+decodedConnectionCorrection p (X q) (readPartial X s q)

private theorem line_derivative (q d : TX P) (t : ℝ) : HasDerivAt (straight q d) d t := by
  have h := ((hasDerivAt_id t).smul_const d).const_add q
  change HasDerivAt (straight q d) (1 • d) t at h
  simpa only [one_smul] using h

private theorem along_native_line {f : TX P→MovingInput} (q d : TX P) (t : ℝ)
    (H : DifferentiableAt ℝ f (straight q d t)) :
    HasDerivAt (fun r=>f (straight q d r)) (readPartial f d (straight q d t)) t :=
  H.hasFDerivAt.comp_hasDerivAt t (line_derivative q d t)

private theorem along_native_line_zero {f : TX P→MovingInput} (q d : TX P)
    (H : DifferentiableAt ℝ f q) :
    HasDerivAt (fun r=>f (straight q d r)) (readPartial f d q) 0 :=
  H.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_derivative q d 0) (by simp [straight])

private theorem mixed_history_partial_commutes {X : TX P→MovingInput} {q : TX P}
    (H : AnalyticAt ℝ X q) (u v : TX P) :
    readPartial (readPartial X u) v q=readPartial (readPartial X v) u q := by
  have D (i j : TX P) : readPartial (readPartial X i) j q=fderiv ℝ (fderiv ℝ X) q j i := by
    let L : ((TX P)→L[ℝ]MovingInput)→L[ℝ]MovingInput:=ContinuousLinearMap.apply ℝ MovingInput i
    exact congrArg (fun M : (TX P)→L[ℝ]MovingInput=>M j)
      ((L.hasFDerivAt.comp q H.fderiv.differentiableAt.hasFDerivAt).fderiv)
  rw [D,D]
  exact H.contDiffAt.isSymmSndFDerivAt_of_omega v u

private theorem third_history_partial_spatial_last {X : TX P→MovingInput} {q : TX P}
    (H : AnalyticAt ℝ X q) (y s : TX P) :
    readPartial (readPartial (readPartial X y) s) s q=
    readPartial (readPartial (readPartial X s) s) y q := by
  have E : readPartial (readPartial X y) s=ᶠ[𝓝 q]readPartial (readPartial X s) y :=
    H.eventually_analyticAt.mono (fun _ h=>mixed_history_partial_commutes h y s)
  have F := congrArg (fun L : (TX P)→L[ℝ]MovingInput=>L s) (E.fderiv_eq (𝕜:=ℝ))
  exact F.trans (mixed_history_partial_commutes (original_ck_partial_analytic H s) y s)

theorem actual_history_mark_first_normal_formula
    (p : ChartParameters) (X : TX P→MovingInput) (q s y : TX P)
    (H : AnalyticAt ℝ X q)
    (M : AnalyticAt ℝ (movingActualMark p) (X q,readPartial X y q)) :
    let J:=actualHistoryAngularLower X y s q
    let b:=fun r : ℝ=>covectorP (movingActualMark p)
      (X (straight q y r),readPartial X y (straight q y r)) (readPartial X s (straight q y r))
    HasDerivAt (fun t=>actualHistoryMark p X y (straight q s t))
      (localJetQ (movingActualMark p) J J.qs+deriv b 0) 0 := by
  intro J b
  let F:=movingActualMark p
  let Z:=fun r : ℝ=>(X (straight q y r),readPartial X y (straight q y r))
  let V:=fun r : ℝ=>readPartial X s (straight q y r)
  have Ys := original_ck_partial_analytic H y
  have Ss := original_ck_partial_analytic H s
  have Z0 : Z 0=(J.q,J.qy) := by simp [Z,straight,J,actualHistoryAngularLower]
  have V0 : V 0=J.qs := by simp [V,straight,J,actualHistoryAngularLower]
  have Zd : HasDerivAt Z (J.qy,J.qyy) 0 :=
    (along_native_line_zero q y H.differentiableAt).prodMk (along_native_line_zero q y Ys.differentiableAt)
  have Vd : HasDerivAt V J.qsy 0 :=
    along_native_line_zero q y Ss.differentiableAt
  have Xd : HasDerivAt (fun r : ℝ=>(X (straight q s r),readPartial X y (straight q s r))) (J.qs,J.qsy) 0 := by
    have h:=(along_native_line_zero q s H.differentiableAt).prodMk (along_native_line_zero q s Ys.differentiableAt)
    rw [mixed_history_partial_commutes H y s] at h
    exact h
  have X0 : (X (straight q s 0),readPartial X y (straight q s 0))=(X q,readPartial X y q) := by simp [straight]
  let L : ((MovingInput×MovingInput)→L[ℝ]ℝ)→L[ℝ](MovingInput→L[ℝ]ℝ) :=
    (ContinuousLinearMap.compL ℝ MovingInput (MovingInput×MovingInput) ℝ).flip
      (ContinuousLinearMap.inr ℝ MovingInput MovingInput)
  have PA : DifferentiableAt ℝ (covectorP F) (J.q,J.qy) := ((L.analyticAt _).comp M.fderiv).differentiableAt
  have PZ := PA.hasFDerivAt.comp_hasDerivAt_of_eq 0 Zd Z0.symm
  have R := linearized_angular_flux F Z V 0 PZ.differentiableAt Vd.differentiableAt
  rw [local_jet_Q_eq F Z 0 J Z0 Zd PA,Z0,V0,Vd.deriv] at R
  have E : (J.qs,J.qsy)=(J.qs,0)+(0,J.qsy) := by simp [Prod.add_def]
  have B : fderiv ℝ F (J.q,J.qy) (J.qs,J.qsy)=localJetQ F J J.qs+deriv b 0 := by
    calc
      _ = covectorS F (J.q,J.qy) J.qs+covectorP F (J.q,J.qy) J.qsy := by
        conv_lhs => rw [E,map_add]
        rfl
      _ = _ := R
  have C := M.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 Xd X0.symm
  rw [←B]
  exact C

theorem actual_history_mark_second_normal_formula
    (p : ChartParameters) (X : TX P→MovingInput) (q s y : TX P)
    (H : AnalyticAt ℝ X q)
    (M : AnalyticAt ℝ (movingActualMark p) (X q,readPartial X y q))
    (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X q))
    (D : (offsetDecodedMatrix p (X q)).det≠0) :
    let J:=actualHistoryAngularLower X y s q
    let At:=actualCoordinateCovariantAccel p X s q
    let b:=fun r : ℝ=>covectorP (movingActualMark p) (X (straight q y r),readPartial X y (straight q y r))
      (actualCoordinateCovariantAccel p X s (straight q y r))
    HasDerivAt (deriv (fun t=>actualHistoryMark p X y (straight q s t)))
      (localJetQ (movingActualMark p) J At+deriv b 0+
        localJetRemainder (movingActualMark p) (fun a=>decodedConnectionCorrection p a.1 a.2) J) 0 := by
  intro J At b
  let F:=movingActualMark p
  let Γ:=fun a : MovingInput×MovingInput=>decodedConnectionCorrection p a.1 a.2
  let Xt:=fun t : ℝ=>(X (straight q s t),readPartial X y (straight q s t))
  let V:=fun t : ℝ=>(readPartial X s (straight q s t),readPartial (readPartial X y) s (straight q s t))
  let Z:=fun r : ℝ=>(X (straight q y r),readPartial X y (straight q y r))
  let W:=fun r : ℝ=>(X (straight q y r),readPartial X s (straight q y r))
  let P:=fun r : ℝ=>readPartial (readPartial X s) s (straight q y r)
  let Ac:=fun r : ℝ=>P r+Γ (W r)
  have Ys := original_ck_partial_analytic H y
  have Ss := original_ck_partial_analytic H s
  have Yss := original_ck_partial_analytic Ys s
  have Sss := original_ck_partial_analytic Ss s
  have Z0 : Z 0=(J.q,J.qy) := by simp [Z,straight,J,actualHistoryAngularLower]
  have W0 : W 0=(J.q,J.qs) := by simp [W,straight,J,actualHistoryAngularLower]
  have X0 : Xt 0=Z 0 := by simp [Xt,Z,straight]
  have V0 : V 0=(J.qs,J.qsy) := by
    simp only [V,straight,zero_smul,add_zero,J,actualHistoryAngularLower]
    exact Prod.ext rfl (mixed_history_partial_commutes H y s)
  have Zd : HasDerivAt Z (J.qy,J.qyy) 0 :=
    (along_native_line_zero q y H.differentiableAt).prodMk (along_native_line_zero q y Ys.differentiableAt)
  have Wd : HasDerivAt W (J.qy,J.qsy) 0 :=
    (along_native_line_zero q y H.differentiableAt).prodMk (along_native_line_zero q y Ss.differentiableAt)
  have ΓA : AnalyticAt ℝ Γ (J.q,J.qs) :=
    analytic_decodedConnectionCorrection p (X q) (readPartial X s q) A D
  have Γd := ΓA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 Wd W0.symm
  have Pd := along_native_line_zero q y Sss.differentiableAt
  have Acd := Pd.fun_add Γd
  have Vd : HasDerivAt V (Ac 0-Γ (W 0),deriv Ac 0-deriv (fun r=>Γ (W r)) 0) 0 := by
    have Vd₀ := (along_native_line_zero q s Ss.differentiableAt).prodMk (along_native_line_zero q s Yss.differentiableAt)
    have aEq : Ac 0-Γ (W 0)=readPartial (readPartial X s) s q := by
      simp [Ac,P,straight]
    have hAc : deriv Ac 0=readPartial (readPartial (readPartial X s) s) y q+
         fderiv ℝ Γ (J.q,J.qs) (J.qy,J.qsy) := Acd.deriv
    have hΓ : deriv (fun r=>Γ (W r)) 0=fderiv ℝ Γ (J.q,J.qs) (J.qy,J.qsy) := Γd.deriv
    rw [aEq,hAc,hΓ,add_sub_cancel_right,←third_history_partial_spatial_last H y s]
    exact Vd₀
  have XtD : ∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt Xt (V t) t := by
    have C : Tendsto (straight q s) (𝓝 (0:ℝ)) (𝓝 q) := by simpa [straight] using (line_derivative q s 0).continuousAt.tendsto
    filter_upwards [C.eventually H.eventually_analyticAt,C.eventually Ys.eventually_analyticAt] with t h k
    exact (along_native_line q s t h.differentiableAt).prodMk (along_native_line q s t k.differentiableAt)
  have Mt : ∀ᶠ t in 𝓝 (0:ℝ),AnalyticAt ℝ F (Xt t) := by
    have Zt := XtD.self_of_nhds.continuousAt.tendsto
    have E : Xt 0=(X q,readPartial X y q):=by simp [Xt,straight]
    rw [E] at Zt
    exact Zt.eventually M.eventually_analyticAt
  let L : ((MovingInput×MovingInput)→L[ℝ]ℝ)→L[ℝ](MovingInput→L[ℝ]ℝ) :=
    (ContinuousLinearMap.compL ℝ MovingInput (MovingInput×MovingInput) ℝ).flip
      (ContinuousLinearMap.inr ℝ MovingInput MovingInput)
  have PA : DifferentiableAt ℝ (covectorP F) (J.q,J.qy) := ((L.analyticAt _).comp M.fderiv).differentiableAt
  have Res := mark_order_two_normal_form F Γ Z W Ac b 0 0 J Mt XtD X0 V0 Z0 Zd W0 Wd
    ΓA.differentiableAt PA Vd Acd.differentiableAt (EventuallyEq.refl _ _)
  have Ac0 : Ac 0=At := by simp [Ac,P,Γ,W,straight,At,actualCoordinateCovariantAccel]
  rw [Ac0] at Res
  exact Res

#print axioms actual_history_mark_first_normal_formula
#print axioms actual_history_mark_second_normal_formula
end
end SAQG.Sections.Gravity.MaterialExterior
