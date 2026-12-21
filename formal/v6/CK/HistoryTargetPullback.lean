import CK.StageGramCarry
import CK.ActualSequentialSlices
/-! Exact first and second ambient field pullback along an analytic
native material history, including the matrix body connection.
This identifies the measured Cauchy lower rows with derivatives of the
actual composed lab/compact fields. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.AnalyticCK SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {E Y A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

theorem analytic_history_second_chain (f : Y→A) (X : E→Y) (q u v : E)
    (F : AnalyticAt ℝ f (X q)) (H : AnalyticAt ℝ X q) :
    fderiv ℝ (fderiv ℝ (f ∘ X)) q u v =
      fderiv ℝ (fderiv ℝ f) (X q) (fderiv ℝ X q u) (fderiv ℝ X q v) +
      fderiv ℝ f (X q) (fderiv ℝ (fderiv ℝ X) q u v) := by
  let J:=fun z=>fderiv ℝ f (X z)
  let K:=fderiv ℝ X
  have HJ : HasFDerivAt J ((fderiv ℝ (fderiv ℝ f) (X q)).comp (K q)) q :=
    F.fderiv.differentiableAt.hasFDerivAt.comp q H.differentiableAt.hasFDerivAt
  have HK : HasFDerivAt K (fderiv ℝ (fderiv ℝ X) q) q:=H.fderiv.differentiableAt.hasFDerivAt
  have E : fderiv ℝ (f ∘ X)=ᶠ[𝓝 q]fun z=>(J z).comp (K z) := by
    filter_upwards [H.eventually_analyticAt,H.continuousAt.tendsto.eventually F.eventually_analyticAt] with z a b
    exact (b.differentiableAt.hasFDerivAt.comp z a.differentiableAt.hasFDerivAt).fderiv
  rw [E.fderiv_eq (𝕜:=ℝ)]
  have I := (HJ.clm_comp HK).fderiv
  rw [I]
  change fderiv ℝ f (X q) (fderiv ℝ (fderiv ℝ X) q u v)+
    fderiv ℝ (fderiv ℝ f) (X q) (fderiv ℝ X q u) (fderiv ℝ X q v)=_
  exact add_comm _ _

theorem analytic_material_field_pulled_back {F : Y→Laboratory} {U C : Y→M3} {X : E→Y} {q : E}
    (H : AnalyticAt ℝ X q) (A : AnalyticFieldAt F U C (X q)) :
    AnalyticFieldAt (F ∘ X) (U ∘ X) (C ∘ X) q :=
  ⟨fun i=>(A.lab i).comp H,A.compact.comp H,A.inverse.comp H,H.continuousAt.tendsto.eventually A.inverseOn⟩

theorem target_velocity_of_actual_history_pullback {F : Y→Laboratory} {U C : Y→M3}
    {X : E→Y} {q : E} (u : E) (H : AnalyticAt ℝ X q) (A : AnalyticFieldAt F U C (X q)) :
    targetVelocity (F ∘ X) (U ∘ X) (C ∘ X) u q=targetVelocity F U C (fderiv ℝ X q u) (X q) := by
  apply Prod.ext
  · funext i
    exact congrArg (fun M : E→L[ℝ]ℝ=>M u) ((A.lab i).differentiableAt.hasFDerivAt.comp q H.differentiableAt.hasFDerivAt).fderiv
  · change C (X q)*fderiv ℝ (U ∘ X) q u=C (X q)*fderiv ℝ U (X q) (fderiv ℝ X q u)
    have DJ : fderiv ℝ (U ∘ X) q u=fderiv ℝ U (X q) (fderiv ℝ X q u) :=
      congrArg (fun L : E→L[ℝ]M3=>L u)
        (A.compact.differentiableAt.hasFDerivAt.comp q H.differentiableAt.hasFDerivAt).fderiv
    exact congrArg (fun B : M3=>C (X q)*B) DJ

private theorem targetSecond_flat {F : Y→Laboratory} {U C : Y→M3} {q u v : Y}
    (A : AnalyticFieldAt F U C q) (i : Fin 5) :
    (secondForm F U C u v q).1 i=fderiv ℝ (fderiv ℝ (fun w=>F w i)) q u v := by
  let ev : (Y→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have a := (ev.hasFDerivAt.comp q (A.lab i).fderiv.differentiableAt.hasFDerivAt).fderiv
  exact congrArg (fun L : Y→L[ℝ]ℝ=>L u) a

private theorem targetSecond_compact {F : Y→Laboratory} {U C : Y→M3} {q u v : Y}
    (A : AnalyticFieldAt F U C q) :
    (secondForm F U C u v q).2=
      compactCovRate (lieRate U C u q) (lieRate U C v q)
        (C q*(fderiv ℝ (fderiv ℝ U) q u v)-lieRate U C u q*lieRate U C v q) := by
  have T : HasDerivAt (straight q u) u 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add q
    change HasDerivAt (straight q u) (1 • u) 0 at h
    simpa only [one_smul] using h
  have J := (lieRate_analytic A.compact A.inverse v).differentiableAt.hasFDerivAt
  have D : mixedLogRate U C u v q=fderiv ℝ (lieRate U C v) q u :=
    (J.comp_hasDerivAt_of_eq 0 T (by simp [straight])).deriv
  change compactCovRate _ _ (fderiv ℝ (lieRate U C v) q u)=_
  rw [←D,genuine_mixed_log_rate U C q u v A.compact A.inverse A.inverseOn];rfl

theorem target_second_form_of_actual_history_pullback {F : Y→Laboratory} {U C : Y→M3}
    {X : E→Y} {q : E} (u v : E) (H : AnalyticAt ℝ X q) (A : AnalyticFieldAt F U C (X q)) :
    secondForm (F ∘ X) (U ∘ X) (C ∘ X) u v q =
      targetVelocity F U C (fderiv ℝ (fderiv ℝ X) q u v) (X q) +
      secondForm F U C (fderiv ℝ X q u) (fderiv ℝ X q v) (X q) := by
  have P:=analytic_material_field_pulled_back H A
  have A1 := target_velocity_of_actual_history_pullback u H A
  have A2 := target_velocity_of_actual_history_pullback v H A
  apply Prod.ext
  · funext i
    rw [targetSecond_flat P i]
    change fderiv ℝ (fderiv ℝ ((fun a=>F a i) ∘ X)) q u v=_
    rw [analytic_history_second_chain (fun a=>F a i) X q u v (A.lab i) H]
    change _=fderiv ℝ (fun a=>F a i) (X q) (fderiv ℝ (fderiv ℝ X) q u v)+_
    rw [targetSecond_flat A i]
    exact add_comm _ _
  · have J1 := congrArg Prod.snd A1
    have J2 := congrArg Prod.snd A2
    change lieRate (U ∘ X) (C ∘ X) u q=lieRate U C (fderiv ℝ X q u) (X q) at J1
    change lieRate (U ∘ X) (C ∘ X) v q=lieRate U C (fderiv ℝ X q v) (X q) at J2
    rw [targetSecond_compact P,J1,J2]
    have D : fderiv ℝ (fderiv ℝ (U ∘ X)) q u v =
        fderiv ℝ (fderiv ℝ U) (X q) (fderiv ℝ X q u) (fderiv ℝ X q v) +
        fderiv ℝ U (X q) (fderiv ℝ (fderiv ℝ X) q u v) :=
      analytic_history_second_chain U X q u v A.compact H
    rw [D]
    change compactCovRate _ _ (C (X q)*(_+_)-_)=
      C (X q)*fderiv ℝ U (X q) (fderiv ℝ (fderiv ℝ X) q u v)+(secondForm F U C _ _ _).2
    rw [targetSecond_compact A,Matrix.mul_add]
    unfold compactCovRate
    abel

#print axioms analytic_history_second_chain
#print axioms analytic_material_field_pulled_back
#print axioms target_velocity_of_actual_history_pullback
#print axioms target_second_form_of_actual_history_pullback
end
end SAQG.Sections.Gravity.MaterialGramConnection
