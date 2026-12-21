import Gravity.MaterialOffsetDecode
import Gravity.MaterialGramProjectionAnalytic

/-! Actual decoded connection correction is analytic jointly in the
moving point and velocity, at a nonzero finite decoded determinant. -/
open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialGramProjection
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 1400

private theorem analytic_eval {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X→E→L[ℝ]F} {v : X→E} {x : X} (hf : AnalyticAt ℝ f x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun q => f q (v q)) x := by
  have h : AnalyticAt ℝ (fun a : (E→L[ℝ]F)×E => a.1 a.2) (f x,v x) :=
    (isBoundedBilinearMap_apply (𝕜:=ℝ) (E:=E) (F:=F)).toContinuousLinearMap.analyticAt_bilinear (f x,v x)
  exact AnalyticAt.comp (f:=fun q => (f q,v q)) h (hf.prod hv)

private theorem flat_form_formula (F : MovingInput→Laboratory) (U C : MovingInput→M3)
    (q v : MovingInput) (i : Fin 5) (h : AnalyticAt ℝ (fun a => F a i) q) :
    (secondForm F U C v v q).1 i=fderiv ℝ (fderiv ℝ (fun a => F a i)) q v v := by
  let ev : (MovingInput→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) v
  have hd := (ev.hasFDerivAt.comp q h.fderiv.differentiableAt.hasFDerivAt).fderiv
  have hh := congrArg (fun L : MovingInput→L[ℝ]ℝ => L v) hd
  exact hh

private theorem body_form_formula {U C : MovingInput→M3}
    {F : MovingInput→Laboratory} (q v : MovingInput) (hU : AnalyticAt ℝ U q)
    (hC : AnalyticAt ℝ C q) (hInv : ∀ᶠ w in 𝓝 q, C w*U w=1) :
    (secondForm F U C v v q).2 =
      C q*(fderiv ℝ (fderiv ℝ U) q v v)-lieRate U C v q*lieRate U C v q := by
  have ht : HasDerivAt (straight q v) v 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
    change HasDerivAt (straight q v) (1 • v) 0 at h
    simpa only [one_smul] using h
  have hD := (lieRate_analytic hU hC v).differentiableAt.hasFDerivAt
  have hL : fderiv ℝ (lieRate U C v) q v=mixedLogRate U C v v q :=
    (hD.comp_hasDerivAt_of_eq 0 ht (by simp [straight])).deriv.symm
  change compactCovRate (lieRate U C v q) (lieRate U C v q) (fderiv ℝ (lieRate U C v) q v)=_
  rw [hL,genuine_mixed_log_rate U C q v v hU hC hInv]
  simp [compactCovRate,bracket]

theorem actual_second_form_joint_analytic (p : ChartParameters) (q v : MovingInput)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) :
    AnalyticTangent (fun x : MovingInput×MovingInput =>
      secondForm (movingLaboratory p) (movingU p) (movingInv p) x.2 x.2 x.1) (q,v) := by
  have he : ∀ᶠ x : MovingInput×MovingInput in 𝓝 (q,v),
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) x.1 :=
    continuousAt_fst.tendsto.eventually h.eventually
  have hz : AnalyticAt ℝ (Prod.snd : MovingInput×MovingInput→MovingInput) (q,v) := analyticAt_snd
  constructor
  · intro i
    have hf := analytic_eval (analytic_eval ((h.lab i).fderiv.fderiv.comp analyticAt_fst) hz) hz
    refine hf.congr ?_
    filter_upwards [he] with x hx
    exact (flat_form_formula (movingLaboratory p) (movingU p) (movingInv p) x.1 x.2 i (hx.lab i)).symm
  · have hf := analytic_eval (analytic_eval (h.compact.fderiv.fderiv.comp analyticAt_fst) hz) hz
    have hv := analytic_eval (h.compact.fderiv.comp analyticAt_fst) hz
    have hc := h.inverse.comp (analyticAt_fst : AnalyticAt ℝ Prod.fst (q,v))
    have hj := hc.mul hv
    refine ((hc.mul hf).sub (hj.mul hj)).congr ?_
    filter_upwards [he] with x hx
    exact (body_form_formula (F:=movingLaboratory p) x.1 x.2 hx.compact hx.inverse hx.inverseOn).symm

private def entryRealCLM (i j : Fin 3) : M3→L[ℝ]ℂ :=
  (Matrix.entryLinearMap ℝ ℂ i j).mkContinuous 1 (by
    intro X
    simpa only [Matrix.entryLinearMap_apply,one_mul] using Matrix.norm_apply_le_linfty_opNorm X i j)

theorem analytic_tangent_reading {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {W : H→Tangent} {x : H} (h : AnalyticTangent W x) (i : Fin 13) :
    AnalyticAt ℝ (fun q => tangentReadings (W q) i) x := by
  have hE (r s : Fin 3) : AnalyticAt ℝ (fun q => (W q).2 r s) x :=
    ((entryRealCLM r s).analyticAt _).comp h.2
  have hR (r s : Fin 3) : AnalyticAt ℝ (fun q => ((W q).2 r s).re) x :=
    (Complex.reCLM.analyticAt _).comp (hE r s)
  have hI (r s : Fin 3) : AnalyticAt ℝ (fun q => ((W q).2 r s).im) x :=
    (Complex.imCLM.analyticAt _).comp (hE r s)
  induction i using Fin.addCases (m:=5) (n:=8) with
  | left k => simpa only [tangentReadings,Fin.addCases_left] using h.1 k
  | right k =>
    simp only [tangentReadings,Fin.addCases_right]
    fin_cases k <;> first | exact hR _ _ | exact hI _ _

theorem actual_decoded_matrix_analytic (p : ChartParameters) (q : MovingInput)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) :
    AnalyticRows (offsetDecodedMatrix p) q := by
  intro i j
  simp only [offsetDecodedMatrix,LinearMap.toMatrix'_apply]
  exact analytic_tangent_reading (targetVelocity_analytic h.lab h.compact h.inverse
    (offsetDirection (Pi.single j 1))) i

theorem actual_decoded_matrix_unit_near (p : ChartParameters) (q : MovingInput)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (h0 : (offsetDecodedMatrix p q).det≠0) :
    ∀ᶠ a in 𝓝 q, (offsetDecodedMatrix p a).det≠0 :=
  (actual_decoded_matrix_analytic p q h).det.continuousAt.eventually_ne h0

attribute [local irreducible] offsetDecodedMatrix decodedOffsetLift

theorem analytic_decodedConnectionCorrection (p : ChartParameters) (q v : MovingInput)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (h0 : (offsetDecodedMatrix p q).det≠0) :
    AnalyticAt ℝ (fun a : MovingInput×MovingInput => decodedConnectionCorrection p a.1 a.2) (q,v) := by
  have hA : AnalyticRows (fun a : MovingInput×MovingInput => (offsetDecodedMatrix p a.1)⁻¹) (q,v) := by
    intro i j
    let scalarEntry : MovingInput→ℝ := fun z => ((offsetDecodedMatrix p z)⁻¹) i j
    let qp : MovingInput×MovingInput→MovingInput := Prod.fst
    have hi : AnalyticAt ℝ scalarEntry q :=
      ((actual_decoded_matrix_analytic p q h).nonsing_inv h0) i j
    have hp : AnalyticAt ℝ qp (q,v) := analyticAt_fst
    change AnalyticAt ℝ (scalarEntry ∘ qp) (q,v)
    exact hi.comp hp
  have hB := actual_second_form_joint_analytic p q v h
  have hv (i : Fin 13) : AnalyticAt ℝ (fun a : MovingInput×MovingInput =>
      decodedOffsetLift p a.1
        (secondForm (movingLaboratory p) (movingU p) (movingInv p) a.2 a.2 a.1) i) (q,v) := by
    unfold decodedOffsetLift
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum Finset.univ fun j _ => (hA i j).mul (analytic_tangent_reading hB j)
  exact (analyticAt_const : AnalyticAt ℝ (fun _ : MovingInput×MovingInput => (0:Spacetime)) (q,v)).prod
    (AnalyticAt.pi hv)

#print axioms actual_second_form_joint_analytic
#print axioms actual_decoded_matrix_unit_near
#print axioms analytic_decodedConnectionCorrection

end
end SAQG.Sections.Gravity.MaterialGramConnection

