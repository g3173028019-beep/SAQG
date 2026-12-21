import Foundation.BarotropicCharacteristicFrame
import Foundation.ClosedCoframePrimitive

/-! Original reverse barotropic construction without supplied null
coordinates. The conserved stress closes the two longitudinally
weighted characteristic covectors in the original chart. Their actual
integrated primitives follow by the checked rectangle FTC. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2200000
namespace SAQG.Foundation.WessZumino
noncomputable section

def reversePhysicalLength (Q : NullTargetMetric NullEmbedChart)
    (U : NullEmbedChart→NullEmbedChart) (p : NullEmbedChart) : ℝ :=
  Real.sqrt (-Q.metric p (U p) (U p))

theorem reversePhysicalLength_contDiff (Q : NullTargetMetric NullEmbedChart)
    (U : NullEmbedChart→NullEmbedChart) (hU : ContDiff ℝ 1 U)
    (h : ∀ p,Q.metric p (U p) (U p)<0) :
    ContDiff ℝ 1 (reversePhysicalLength Q U) :=
  (((Q.smooth.clm_apply hU).clm_apply hU).neg).sqrt (fun p=>neg_ne_zero.mpr (h p).ne)

private theorem reverseSquareLength_jet (Q : NullTargetMetric NullEmbedChart)
    (U : NullEmbedChart→NullEmbedChart) (hU : Differentiable ℝ U)
    (V : NullEmbedChart→NullEmbedChart) (p : NullEmbedChart) :
    dR (fun x=>Q.metric x (U x) (U x)) p (V p)=
      2*Q.metric p (U p) (covariantAccelerationChart Q V U p) := by
  change dR (fun x=>Q.metric (id x) (U x) (U x)) p (V p)=_
  rw [nullMetricPair_derivative Q id U U p (V p) differentiableAt_id (hU p) (hU p)]
  have E : nullEmbedCov Q id U p (V p)=covariantAccelerationChart Q V U p := by
    simp [nullEmbedCov,nullEmbedJet,covariantAccelerationChart]
  rw [E]
  simp only [id_eq]
  rw [Q.symmetric p (covariantAccelerationChart Q V U p) (U p)]
  ring

private theorem reverse_dR_neg (f : NullEmbedChart→ℝ) (p v : NullEmbedChart)
    (h : DifferentiableAt ℝ f p) :
    dR (fun x=>-f x) p v= -dR f p v := by
  unfold dR
  change fderiv ℝ (-f) p v=_
  rw [h.hasFDerivAt.neg.fderiv]
  rfl

private theorem reverse_dR_sqrt (f : NullEmbedChart→ℝ) (p v : NullEmbedChart)
    (h : DifferentiableAt ℝ f p) (hp : f p≠0) :
    dR (fun x=>Real.sqrt (f x)) p v=dR f p v/(2*Real.sqrt (f p)) := by
  unfold dR
  rw [(h.hasFDerivAt.sqrt hp).fderiv]
  change (1/(2*Real.sqrt (f p)))*fderiv ℝ f p v=_
  rw [one_div,mul_comm,div_eq_mul_inv]

theorem actual_reversePhysicalLength_transport (Q : NullTargetMetric NullEmbedChart)
    (U : NullEmbedChart→NullEmbedChart) (hU : ContDiff ℝ 1 U)
    (V : NullEmbedChart→NullEmbedChart) (p : NullEmbedChart) (r : ℝ)
    (hL : Q.metric p (U p) (U p)<0)
    (h : covariantAccelerationChart Q V U p=r • U p) :
    dR (reversePhysicalLength Q U) p (V p)=r*reversePhysicalLength Q U p := by
  let f := fun x=>Q.metric x (U x) (U x)
  have Hf : DifferentiableAt ℝ f p :=
    ((Q.smooth.clm_apply hU).clm_apply hU).differentiable (by decide) p
  have L : 0<reversePhysicalLength Q U p := Real.sqrt_pos.2 (neg_pos.mpr hL)
  have E : (reversePhysicalLength Q U p)^2= -f p := Real.sq_sqrt (neg_nonneg.mpr hL.le)
  have J : dR f p (V p)=2*r*f p := by
    rw [reverseSquareLength_jet Q U (hU.differentiable (by decide)) V p,h,map_smul]
    change 2*(r*f p)=_
    ring
  change dR (fun x=>Real.sqrt (-f x)) p (V p)=_
  have Hd : DifferentiableAt ℝ (fun x=>-f x) p := Hf.neg
  rw [reverse_dR_sqrt _ _ _ Hd (neg_ne_zero.mpr hL.ne),reverse_dR_neg f p _ Hf,J]
  change -(2*r*f p)/(2*reversePhysicalLength Q U p)=_
  have E' : -(2*r*f p)=2*reversePhysicalLength Q U p*(r*reversePhysicalLength Q U p) := by
    linear_combination -2*r*E
  rw [E']
  field_simp [L.ne']

def lowCharacteristicWeight (Q : NullTargetMetric NullEmbedChart) (F : BarotropicFrame) (p : NullEmbedChart) : ℝ :=
  reversePhysicalLength Q F.A p/F.D p

def highCharacteristicWeight (Q : NullTargetMetric NullEmbedChart) (F : BarotropicFrame) (p : NullEmbedChart) : ℝ :=
  reversePhysicalLength Q F.B p/F.D p

def lowCoframeP (Q : NullTargetMetric NullEmbedChart) (F : BarotropicFrame) (p : NullEmbedChart) : ℝ :=
  F.high p*lowCharacteristicWeight Q F p
def lowCoframeQ (Q : NullTargetMetric NullEmbedChart) (F : BarotropicFrame) (p : NullEmbedChart) : ℝ :=
  -lowCharacteristicWeight Q F p
def highCoframeP (Q : NullTargetMetric NullEmbedChart) (F : BarotropicFrame) (p : NullEmbedChart) : ℝ :=
  -F.low p*highCharacteristicWeight Q F p
def highCoframeQ (Q : NullTargetMetric NullEmbedChart) (F : BarotropicFrame) (p : NullEmbedChart) : ℝ :=
  highCharacteristicWeight Q F p

theorem reverse_frame_A_smooth (F : BarotropicFrame) : ContDiff ℝ 1 F.A :=
  contDiff_const.prodMk F.low_smooth
theorem reverse_frame_B_smooth (F : BarotropicFrame) : ContDiff ℝ 1 F.B :=
  contDiff_const.prodMk F.high_smooth
theorem reverse_frame_D_smooth (F : BarotropicFrame) : ContDiff ℝ 1 F.D :=
  F.high_smooth.sub F.low_smooth

private theorem reverse_frame_gap_jet (F : BarotropicFrame) (p : NullEmbedChart) :
    dR F.D p (F.A p)=(F.rotation p+dR F.low p nullV)*F.D p ∧
    dR F.D p (F.B p)=(F.rotation p+dR F.high p nullV)*F.D p := by
  have N : F.D p≠0 := (sub_pos.mpr (F.ordered p)).ne'
  have J (v : NullEmbedChart) : dR F.D p v=dR F.high p v-dR F.low p v :=
    reverse_dR_sub (F.high_smooth.differentiable (by decide) p) (F.low_smooth.differentiable (by decide) p)
  constructor <;> rw [J] <;> unfold BarotropicFrame.rotation BarotropicFrame.A BarotropicFrame.B <;>
    simp only [reverse_directional_basis] <;> field_simp [N] <;> unfold BarotropicFrame.D <;> ring

theorem original_actual_barotropic_weighted_coframe_closed
    (Q : NullTargetMetric NullEmbedChart) (F : BarotropicFrame)
    (hA : ∀ p,Q.metric p (F.A p) (F.A p)<0) (hB : ∀ p,Q.metric p (F.B p) (F.B p)<0)
    (h : ∀ p,reverseDensitizedDivergence Q F.density p=0) :
    ContDiff ℝ 1 (lowCoframeP Q F) ∧ ContDiff ℝ 1 (lowCoframeQ Q F) ∧
    ContDiff ℝ 1 (highCoframeP Q F) ∧ ContDiff ℝ 1 (highCoframeQ Q F) ∧
    (∀ p,dR (lowCoframeP Q F) p nullV=dR (lowCoframeQ Q F) p nullU) ∧
    (∀ p,dR (highCoframeP Q F) p nullV=dR (highCoframeQ Q F) p nullU) := by
  have wA := reversePhysicalLength_contDiff Q F.A (reverse_frame_A_smooth F) hA
  have wB := reversePhysicalLength_contDiff Q F.B (reverse_frame_B_smooth F) hB
  have wD := reverse_frame_D_smooth F
  have nz (p : NullEmbedChart) : F.D p≠0 := (sub_pos.mpr (F.ordered p)).ne'
  have CA : ContDiff ℝ 1 (lowCharacteristicWeight Q F) := wA.div wD nz
  have CB : ContDiff ℝ 1 (highCharacteristicWeight Q F) := wB.div wD nz
  have jets (p : NullEmbedChart) :
      dR (lowCharacteristicWeight Q F) p (F.B p)=
        -(dR F.high p nullV)*lowCharacteristicWeight Q F p ∧
      dR (highCharacteristicWeight Q F) p (F.A p)=
        -(dR F.low p nullV)*highCharacteristicWeight Q F p := by
    have tr := actualBarotropicFrame_transport F Q p (h p)
    have G := reverse_frame_gap_jet F p
    constructor
    · unfold lowCharacteristicWeight
      rw [reverse_dR_div _ _ _ _ (wA.differentiable (by decide) p) (wD.differentiable (by decide) p) (nz p),
        actual_reversePhysicalLength_transport Q F.A (reverse_frame_A_smooth F) F.B p
          (F.rotation p) (hA p) tr.2,G.2]
      field_simp [nz p]
      ring
    · unfold highCharacteristicWeight
      rw [reverse_dR_div _ _ _ _ (wB.differentiable (by decide) p) (wD.differentiable (by decide) p) (nz p),
        actual_reversePhysicalLength_transport Q F.B (reverse_frame_B_smooth F) F.A p
          (F.rotation p) (hB p) tr.1,G.1]
      field_simp [nz p]
      ring
  refine ⟨F.high_smooth.mul CA,CA.neg,F.low_smooth.neg.mul CB,CB,?_,?_⟩
  · intro p
    have J := (jets p).1
    rw [BarotropicFrame.B,reverse_directional_basis] at J
    unfold lowCoframeP lowCoframeQ
    rw [reverse_dR_mul (F.high_smooth.differentiable (by decide) p) (CA.differentiable (by decide) p),
      reverse_dR_neg _ _ _ (CA.differentiable (by decide) p)]
    linear_combination J
  · intro p
    have J := (jets p).2
    rw [BarotropicFrame.A,reverse_directional_basis] at J
    unfold highCoframeP highCoframeQ
    have H : DifferentiableAt ℝ (fun x : NullEmbedChart=>-F.low x) p :=
      (F.low_smooth.differentiable (by decide) p).neg
    rw [reverse_dR_mul H (CB.differentiable (by decide) p),
      reverse_dR_neg _ _ _ (F.low_smooth.differentiable (by decide) p)]
    linear_combination -J

theorem original_actual_barotropic_characteristic_primitives
    (Q : NullTargetMetric NullEmbedChart) (F : BarotropicFrame)
    (hA : ∀ p,Q.metric p (F.A p) (F.A p)<0) (hB : ∀ p,Q.metric p (F.B p) (F.B p)<0)
    (h : ∀ p,reverseDensitizedDivergence Q F.density p=0) :
    ∃ α β : NullEmbedChart→ℝ, ContDiff ℝ 2 α ∧ ContDiff ℝ 2 β ∧
      ∀ p, dR α p (F.A p)=reversePhysicalLength Q F.A p ∧ dR α p (F.B p)=0 ∧
        dR β p (F.A p)=0 ∧ dR β p (F.B p)=reversePhysicalLength Q F.B p := by
  let α := rectanglePrimitive (lowCoframeP Q F) (lowCoframeQ Q F)
  let β := rectanglePrimitive (highCoframeP Q F) (highCoframeQ Q F)
  obtain ⟨a,b,c,d,H₁,H₂⟩ := original_actual_barotropic_weighted_coframe_closed Q F hA hB h
  refine ⟨α,β,actual_rectangle_primitive_smooth _ _ a b H₁,
    actual_rectangle_primitive_smooth _ _ c d H₂,fun p=>?_⟩
  have G := actual_rectangle_primitive_readback _ _ a b H₁ p
  have H := actual_rectangle_primitive_readback _ _ c d H₂ p
  change (∀ v,dR α p v=_) at G
  change (∀ v,dR β p v=_) at H
  rw [G,G,H,H]
  simp only [BarotropicFrame.A,BarotropicFrame.B,lowCoframeP,lowCoframeQ,highCoframeP,highCoframeQ,
    lowCharacteristicWeight,highCharacteristicWeight]
  have N : F.D p≠0 := (sub_pos.mpr (F.ordered p)).ne'
  constructor
  · field_simp [N]
    unfold BarotropicFrame.D
    ring
  · refine ⟨by ring,by ring,?_⟩
    field_simp [N]
    unfold BarotropicFrame.D
    ring

#print axioms actual_reversePhysicalLength_transport
#print axioms original_actual_barotropic_weighted_coframe_closed
#print axioms original_actual_barotropic_characteristic_primitives
end
end SAQG.Foundation.WessZumino
