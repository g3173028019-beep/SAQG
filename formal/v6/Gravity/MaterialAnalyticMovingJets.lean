import Gravity.MaterialAnalyticConnectionDecode
import Gravity.MaterialCKJetOrder

/-! Actual analytic dependence of covariant first/second target data on
moving coordinate and direction arguments, and of P/Q/remainder on
lower angular jets only. -/
open Filter Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 1200
variable {H E F' : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {h : H}

private theorem evalAt {L : H→E→L[ℝ]F'} {v : H→E}
    (hL : AnalyticAt ℝ L h) (hv : AnalyticAt ℝ v h) :
    AnalyticAt ℝ (fun a => L a (v a)) h := by
  have hh : AnalyticAt ℝ (fun a : (E→L[ℝ]F')×E => a.1 a.2) (L h,v h) :=
    (isBoundedBilinearMap_apply (𝕜:=ℝ) (E:=E) (F:=F')).toContinuousLinearMap.analyticAt_bilinear (L h,v h)
  exact AnalyticAt.comp (f:=fun a => (L a,v a)) hh (hL.prod hv)

theorem targetVelocity_of_analytic_jet {F : E→Laboratory} {U C : E→M3}
    {q v : H→E} (hf : AnalyticFieldAt F U C (q h))
    (hq : AnalyticAt ℝ q h) (hv : AnalyticAt ℝ v h) :
    AnalyticTangent (fun a => targetVelocity F U C (v a) (q a)) h := by
  exact ⟨fun i => evalAt ((hf.lab i).fderiv.comp hq) hv,
    (hf.inverse.comp hq).mul (evalAt (hf.compact.fderiv.comp hq) hv)⟩

private theorem flat_form_mixed (F : E→Laboratory) (U C : E→M3)
    (q u v : E) (i : Fin 5) (h : AnalyticAt ℝ (fun a => F a i) q) :
    (secondForm F U C u v q).1 i=fderiv ℝ (fderiv ℝ (fun a => F a i)) q u v := by
  let ev : (E→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) v
  have hd := (ev.hasFDerivAt.comp q h.fderiv.differentiableAt.hasFDerivAt).fderiv
  exact congrArg (fun L : E→L[ℝ]ℝ => L u) hd

private def jointBodyCurrent (U C : E→M3) : E×E→M3 :=
  fun a => lieRate U C a.2 a.1

private theorem jointBodyCurrent_analytic {F : E→Laboratory} {U C : E→M3} {q v : E}
    (hf : AnalyticFieldAt F U C q) :
    AnalyticAt ℝ (jointBodyCurrent U C) (q,v) :=
  (targetVelocity_of_analytic_jet (q:=Prod.fst) (v:=Prod.snd) hf analyticAt_fst analyticAt_snd).2

private theorem variable_body_direction_chain {U C : E→M3} {q u v : E}
    (hJ : AnalyticAt ℝ (jointBodyCurrent U C) (q,v)) :
    fderiv ℝ (lieRate U C v) q u =
      fderiv ℝ (jointBodyCurrent U C) (q,v) (u,0) := by
  let inc : E →L[ℝ] E×E := ContinuousLinearMap.inl ℝ E E
  have hi : HasFDerivAt (fun p : E => (p,v)) inc q := by
    let hf1 : HasFDerivAt (fun x : E => x) (ContinuousLinearMap.id ℝ E) q :=
      hasFDerivAt_id (𝕜:=ℝ) q
    let hf2 : HasFDerivAt (fun _ : E => v) (0 : E→L[ℝ]E) q :=
      hasFDerivAt_const (𝕜:=ℝ) v q
    exact hf1.prodMk hf2
  have h := (hJ.differentiableAt.hasFDerivAt.comp q hi).fderiv
  exact congrArg (fun A : E→L[ℝ]M3 => A u) h

theorem secondForm_of_analytic_jet {F : E→Laboratory} {U C : E→M3}
    {q u v : H→E} (hf : AnalyticFieldAt F U C (q h))
    (hq : AnalyticAt ℝ q h) (hu : AnalyticAt ℝ u h) (hv : AnalyticAt ℝ v h) :
    AnalyticTangent (fun a => secondForm F U C (u a) (v a) (q a)) h := by
  have he := hq.continuousAt.tendsto.eventually hf.eventually
  constructor
  · intro i
    refine (evalAt (evalAt ((hf.lab i).fderiv.fderiv.comp hq) hu) hv).congr ?_
    filter_upwards [he] with x hx
    exact (flat_form_mixed F U C (q x) (u x) (v x) i (hx.lab i)).symm
  · let G : H→E×E := fun a => (q a,v a)
    have hG : AnalyticAt ℝ G h := hq.prod hv
    have hR := jointBodyCurrent_analytic (v:=v h) hf
    let V : H→E×E := fun a => (u a,0)
    have hV : AnalyticAt ℝ V h := hu.prod analyticAt_const
    have hD := evalAt (AnalyticAt.comp (f:=G) hR.fderiv hG) hV
    have hJu := (targetVelocity_of_analytic_jet hf hq hu).2
    have hJv := (targetVelocity_of_analytic_jet hf hq hv).2
    have huV := hJu.mul hJv
    have hvU := hJv.mul hJu
    refine (hD.add
      ((analyticAt_const : AnalyticAt ℝ (fun _ : H => (1/2:ℝ)) h).smul (huV.sub hvU))).congr ?_
    filter_upwards [he] with x hx
    have hd := variable_body_direction_chain (u:=u x)
      (jointBodyCurrent_analytic (v:=v x) hx)
    change compactCovRate (lieRate U C (u x) (q x)) (lieRate U C (v x) (q x))
      (fderiv ℝ (jointBodyCurrent U C) (q x,v x) (u x,0)) = _
    rw [← hd]
    rfl


#print axioms targetVelocity_of_analytic_jet
#print axioms secondForm_of_analytic_jet
end
end SAQG.Sections.Gravity.MaterialGramConnection

