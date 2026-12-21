import Foundation.ReverseLongitudinalCartan
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Source 631–643: conservation before and after densitization, using
the actual determinant derivative from metric compatibility of q.
The trace term is derived, not supplied as an independent volume law. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1900000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino
noncomputable section

def intrinsicTraceConn (Q : NullTargetMetric NullEmbedChart) (p a : NullEmbedChart) : ℝ :=
  (Q.conn p a nullU).1+(Q.conn p a nullV).2

def intrinsicQDet (Q : NullTargetMetric NullEmbedChart) (p : NullEmbedChart) : ℝ :=
  (intrinsicNullQ Q p).det

def intrinsicQVolume (Q : NullTargetMetric NullEmbedChart) (p : NullEmbedChart) : ℝ :=
  Real.sqrt (-intrinsicQDet Q p)

private theorem reverseCLM_smul_apply (r : ℝ) {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A→L[ℝ]B) (a : A) : (r • L) a = r • L a := rfl

private theorem reverseCLM_neg_apply {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A→L[ℝ]B) (a : A) : (-L) a = -L a := rfl

theorem intrinsicMetric_basis_pair (Q : NullTargetMetric NullEmbedChart) (p w : NullEmbedChart) :
    Q.metric p w nullU = w.1*(intrinsicNullQ Q p).tt+w.2*(intrinsicNullQ Q p).ts ∧
      Q.metric p w nullV = w.1*(intrinsicNullQ Q p).ts+w.2*(intrinsicNullQ Q p).ss := by
  have H : w=w.1 • nullU+w.2 • nullV := by
    ext <;> simp [nullU,nullV]
  have F (v : NullEmbedChart) :
      Q.metric p w v=w.1*Q.metric p nullU v+w.2*Q.metric p nullV v := by
    calc
      _ = Q.metric p (w.1 • nullU+w.2 • nullV) v := congrArg (fun s=>Q.metric p s v) H
      _ = _ := by simp [map_add,map_smul,nullCLM_add_apply,reverseCLM_smul_apply,smul_eq_mul]
  constructor
  · rw [F,intrinsicNullQ_entries,Q.symmetric p nullV nullU]
  · rw [F,intrinsicNullQ_entries]

theorem intrinsicMetric_entry_jet (Q : NullTargetMetric NullEmbedChart) (p dir a b : NullEmbedChart) :
    dR (fun x=>Q.metric x a b) p dir=
      Q.metric p (Q.conn p dir a) b+Q.metric p a (Q.conn p dir b) := by
  have h := (Q.smooth.differentiable (by decide) p).hasFDerivAt
  have h₁ := (h.clm_apply (hasFDerivAt_const a p)).clm_apply (hasFDerivAt_const b p)
  have H : dR (fun x=>Q.metric x a b) p dir = fderiv ℝ Q.metric p dir a b := by
    unfold dR
    rw [h₁.fderiv]
    simp [nullCLM_add_apply]
  rw [H,Q.compatible]

theorem reverse_dR_mul {f g : NullEmbedChart→ℝ} {p a : NullEmbedChart}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dR (fun x=>f x*g x) p a=dR f p a*g p+f p*dR g p a := by
  unfold dR
  change fderiv ℝ (f*g) p a=_
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [nullCLM_add_apply,reverseCLM_smul_apply,smul_eq_mul,mul_comm,add_comm]

theorem reverse_dR_sub {f g : NullEmbedChart→ℝ} {p a : NullEmbedChart}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dR (fun x=>f x-g x) p a=dR f p a-dR g p a := by
  unfold dR
  change fderiv ℝ (f-g) p a=_
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl

theorem actual_metric_determinant_trace_jet (Q : NullTargetMetric NullEmbedChart)
    (p a : NullEmbedChart) :
    dR (intrinsicQDet Q) p a=2*intrinsicQDet Q p*intrinsicTraceConn Q p a := by
  let H := intrinsicNullQCoefficients Q
  let A := fun x=>(intrinsicNullQ Q x).tt
  let B := fun x=>(intrinsicNullQ Q x).ts
  let C := fun x=>(intrinsicNullQ Q x).ss
  have dA : DifferentiableAt ℝ A p := H.tt_smooth.differentiable (by decide) p
  have dB : DifferentiableAt ℝ B p := H.ts_smooth.differentiable (by decide) p
  have dC : DifferentiableAt ℝ C p := H.ss_smooth.differentiable (by decide) p
  change dR (fun x=>A x*C x-B x*B x) p a=2*(A p*C p-B p*B p)*intrinsicTraceConn Q p a
  have dAC : DifferentiableAt ℝ (fun x=>A x*C x) p := dA.mul dC
  have dBB : DifferentiableAt ℝ (fun x=>B x*B x) p := dB.mul dB
  rw [reverse_dR_sub dAC dBB,reverse_dR_mul dA dC,reverse_dR_mul dB dB]
  let u := Q.conn p a nullU
  let v := Q.conn p a nullV
  have aForm : A = fun x=>Q.metric x nullU nullU := funext
    (fun x=>congrArg Sym2.tt (intrinsicNullQ_entries Q x))
  have bForm : B = fun x=>Q.metric x nullU nullV := funext
    (fun x=>congrArg Sym2.ts (intrinsicNullQ_entries Q x))
  have cForm : C = fun x=>Q.metric x nullV nullV := funext
    (fun x=>congrArg Sym2.ss (intrinsicNullQ_entries Q x))
  have eA : dR A p a=2*(u.1*A p+u.2*B p) := by
    calc
      _ = Q.metric p u nullU+Q.metric p nullU u := by
        rw [aForm,intrinsicMetric_entry_jet]
      _ = _ := by
        rw [Q.symmetric p nullU u,(intrinsicMetric_basis_pair Q p u).1]
        change u.1*A p+u.2*B p+(u.1*A p+u.2*B p)=_
        ring
  have eB : dR B p a=u.1*B p+u.2*C p+(v.1*A p+v.2*B p) := by
    calc
      _ = Q.metric p u nullV+Q.metric p nullU v := by
        rw [bForm,intrinsicMetric_entry_jet]
      _ = _ := by
        rw [Q.symmetric p nullU v,(intrinsicMetric_basis_pair Q p u).2,
          (intrinsicMetric_basis_pair Q p v).1]
  have eC : dR C p a=2*(v.1*B p+v.2*C p) := by
    calc
      _ = Q.metric p v nullV+Q.metric p nullV v := by
        rw [cForm,intrinsicMetric_entry_jet]
      _ = _ := by
        rw [Q.symmetric p nullV v,(intrinsicMetric_basis_pair Q p v).2]
        change v.1*B p+v.2*C p+(v.1*B p+v.2*C p)=_
        ring
  rw [eA,eB,eC]
  change _=2*(A p*C p-B p*B p)*(u.1+v.2)
  ring

theorem intrinsicQDet_smooth (Q : NullTargetMetric NullEmbedChart) :
    ContDiff ℝ 1 (intrinsicQDet Q) :=
  let W := intrinsicNullQCoefficients Q
  (W.tt_smooth.mul W.ss_smooth).sub (W.ts_smooth.mul W.ts_smooth)

theorem actual_intrinsic_volume_trace_jet (Q : NullTargetMetric NullEmbedChart)
    (p a : NullEmbedChart) (h : intrinsicQDet Q p<0) :
    dR (intrinsicQVolume Q) p a=intrinsicQVolume Q p*intrinsicTraceConn Q p a := by
  have c := ((intrinsicQDet_smooth Q).differentiable (by decide) p).hasFDerivAt.neg
  have H := c.sqrt (neg_ne_zero.mpr h.ne)
  let W := intrinsicQVolume Q p
  have n : W≠0 := (Real.sqrt_pos.2 (neg_pos.mpr h)).ne'
  have e : W^2= -intrinsicQDet Q p := Real.sq_sqrt (neg_nonneg.mpr h.le)
  change HasFDerivAt (intrinsicQVolume Q) _ p at H
  unfold dR
  rw [H.fderiv]
  change (1/(2*W))*(-fderiv ℝ (intrinsicQDet Q) p a)=W*intrinsicTraceConn Q p a
  rw [show fderiv ℝ (intrinsicQDet Q) p a=2*intrinsicQDet Q p*intrinsicTraceConn Q p a from
    actual_metric_determinant_trace_jet Q p a]
  have Z : -(2*intrinsicQDet Q p*intrinsicTraceConn Q p a)=
      2*W*(W*intrinsicTraceConn Q p a) := by
    linear_combination -2*intrinsicTraceConn Q p a*e
  rw [Z]
  field_simp [n]

def originalCovariantStressDivergence (Q : NullTargetMetric NullEmbedChart)
    (t : NullEmbedChart→Sym2 ℝ) (p : NullEmbedChart) : NullEmbedChart :=
  reverseDensitizedDivergence Q t p+
    (intrinsicTraceConn Q p nullU*(t p).tt+intrinsicTraceConn Q p nullV*(t p).ts) • nullU+
    (intrinsicTraceConn Q p nullU*(t p).ts+intrinsicTraceConn Q p nullV*(t p).ss) • nullV

theorem original_stress_densitization_conservation (T : ℝ) (_hT : T≠0)
    (Q : NullTargetMetric NullEmbedChart) (t : C1FaceCoefficients NullEmbedChart)
    (p : NullEmbedChart) (h : intrinsicQDet Q p<0) :
    reverseDensitizedDivergence Q
      (fun x=>macroDensitizedStress T (intrinsicNullQ Q x) (t.form x)) p =
      (-intrinsicQVolume Q p/T) • originalCovariantStressDivergence Q t.form p := by
  let r : NullEmbedChart→ℝ := fun x=> -(T⁻¹)*intrinsicQVolume Q x
  have re (x : NullEmbedChart) : -intrinsicQVolume Q x/T=r x := by
    unfold r
    rw [div_eq_mul_inv]
    ring
  have dv : DifferentiableAt ℝ (intrinsicQVolume Q) p :=
      ((intrinsicQDet_smooth Q).differentiable (by decide) p).neg.sqrt (neg_ne_zero.mpr h.ne)
  have rD : DifferentiableAt ℝ r p := dv.const_mul (-(T⁻¹))
  have rr (a : NullEmbedChart) : dR r p a=r p*intrinsicTraceConn Q p a := by
    have HD := dv.hasFDerivAt.const_mul (-(T⁻¹))
    change HasFDerivAt r _ p at HD
    unfold dR
    rw [HD.fderiv]
    change -(T⁻¹)*fderiv ℝ (intrinsicQVolume Q) p a=r p*intrinsicTraceConn Q p a
    rw [show fderiv ℝ (intrinsicQVolume Q) p a=intrinsicQVolume Q p*intrinsicTraceConn Q p a from
      actual_intrinsic_volume_trace_jet Q p a h]
    unfold r
    ring
  have aD := t.tt_smooth.differentiable (by decide) p
  have bD := t.ts_smooth.differentiable (by decide) p
  have cD := t.ss_smooth.differentiable (by decide) p
  have E : (fun x=>macroDensitizedStress T (intrinsicNullQ Q x) (t.form x))=
      (fun x=>auxScale (r x) (t.form x)) := by
    funext x
    change auxScale (-intrinsicQVolume Q x/T) (t.form x)=_
    rw [re]
  rw [E,re]
  unfold originalCovariantStressDivergence reverseDensitizedDivergence
  simp only [auxScale,reverse_dR_mul rD aD,reverse_dR_mul rD bD,reverse_dR_mul rD cD,rr]
  ext <;> simp [nullU,nullV] <;> ring

#print axioms actual_metric_determinant_trace_jet
#print axioms actual_intrinsic_volume_trace_jet
#print axioms original_stress_densitization_conservation
end
end SAQG.Foundation.WessZumino
