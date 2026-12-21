import Gravity.MaterialActualTameNativeDecode
import Gravity.MaterialActualTameCompactEstimate

/-! Actual derivative cost of the native first-jet registration readout.
The original same-body metric decoder has order two. Its actual
registration derivative sees at most one additional angular derivative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets MaterialLinearExpression

def actualTameMarkBasis (i : Fin 13) : MovingInput := offsetDirection (Pi.single i 1)

theorem actual_tame_mark_basis_linear (L : MovingInput→L[ℝ]ℝ) (v : FieldOffsets) :
    L (offsetDirection v)=∑ i,L (actualTameMarkBasis i)*v i := by
  let S : FieldOffsets→L[ℝ]MovingInput :=
    ContinuousLinearMap.inr ℝ Spacetime FieldOffsets
  have vrep : v=∑ i : Fin 13,v i • (Pi.single i 1 : FieldOffsets) := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  calc
    L (offsetDirection v) = (L.comp S) v := rfl
    _ = (L.comp S) (∑ i : Fin 13,v i • (Pi.single i 1 : FieldOffsets)) := congrArg _ vrep
    _ = _ := by
      simp only [map_sum,map_smul,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      change v i*L (actualTameMarkBasis i)=L (actualTameMarkBasis i)*v i
      ring

def actualNativeDirectionalMarkVariation (p : ChartParameters)
    (z : MovingInput→MovingInput×MovingInput) (v : MovingInput→FieldOffsets)
    (dy : MovingInput) (q : MovingInput) : ℝ :=
  covectorS (movingActualMark p) (z q) (offsetDirection (v q))+
    covectorP (movingActualMark p) (z q)
      (offsetDirection (fun i=>scalarPartial (fun x=>v x i) dy q))

private def nativeLinearMarkExpression
    (V : Fin 13→MaterialMetricExpression MovingInput)
    (S P : Fin 13→MovingInput→ℝ) (dy : MovingInput) : MaterialMetricExpression MovingInput :=
  .add (finSum 13 fun i=>.scale (S i) (V i))
    (finSum 13 fun i=>.scale (P i) (.diff dy (V i)))

private theorem nativeLinearMark_evaluate
    (V : Fin 13→MaterialMetricExpression MovingInput) (S P : Fin 13→MovingInput→ℝ)
    (dy q : MovingInput) (h : (Fin 4×Fin 4)→MovingInput→ℝ) (v : MovingInput→FieldOffsets)
    (he : ∀ i,eval h (V i)=ᶠ[𝓝 q](fun x=>v x i)) :
    eval h (nativeLinearMarkExpression V S P dy) q =
      (∑ i,S i q*v q i)+(∑ i,P i q*scalarPartial (fun x=>v x i) dy q) := by
  simp only [nativeLinearMarkExpression,eval,eval_finSum]
  have A : (∑ i,S i q*eval h (V i) q)=∑ i,S i q*v q i :=
    Finset.sum_congr rfl (fun i _=>congrArg (fun a=>S i q*a) (he i).eq_of_nhds)
  have B : (∑ i,P i q*scalarPartial (eval h (V i)) dy q)=
      ∑ i,P i q*scalarPartial (fun x=>v x i) dy q := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun T : MovingInput→L[ℝ]ℝ=>P i q*T dy) (he i).fderiv_eq
  exact congrArg₂ (·+·) A B

def actualTameMarkReadoutExpression (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C : MovingInput→MaterialSmallMatrix)
    (z : MovingInput→MovingInput×MovingInput) (dy : MovingInput) :
    MaterialMetricExpression MovingInput :=
  nativeLinearMarkExpression (actualTameDecodedMetricExpression p d N C)
    (fun i x=>covectorS (movingActualMark p) (z x) (actualTameMarkBasis i))
    (fun i x=>covectorP (movingActualMark p) (z x) (actualTameMarkBasis i)) dy

theorem original_actual_tame_mark_readout_expression_exact
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C h : MovingInput→MaterialSmallMatrix)
    (z : MovingInput→MovingInput×MovingInput) (dy : MovingInput)
    {O : Set MovingInput} (hO : IsOpen O)
    (gRank : ∀ q∈O,(actualMaterialGramArray p.κ (movingLaboratory p) (movingU p) (movingInv p) d q).det≠0) :
    EqOn (eval (actualMetricJetSlots h) (actualTameMarkReadoutExpression p d N C z dy))
      (actualNativeDirectionalMarkVariation p z (actualDecodedMaterialMetricTest p d N C h) dy) O := by
  intro q hq
  let v := actualDecodedMaterialMetricTest p d N C h
  let E := actualTameDecodedMetricExpression p d N C
  have he (i : Fin 13) : (eval (actualMetricJetSlots h) (E i))=ᶠ[𝓝 q](fun x=>v x i) := by
    have nO : ∀ᶠ x in 𝓝 q,x∈O := hO.mem_nhds hq
    apply nO.mono
    intro x hx
    have ng : ∀ᶠ y in 𝓝 x,y∈O := hO.mem_nhds hx
    exact original_actual_tame_decoded_metric_expression_exact p d N C h x
      (ng.mono fun y hy=>gRank y hy) i
  have M := nativeLinearMark_evaluate E
    (fun i x=>covectorS (movingActualMark p) (z x) (actualTameMarkBasis i))
    (fun i x=>covectorP (movingActualMark p) (z x) (actualTameMarkBasis i)) dy q
    (actualMetricJetSlots h) v he
  exact M.trans (congrArg₂ (·+·)
    (actual_tame_mark_basis_linear (covectorS (movingActualMark p) (z q)) (v q)).symm
    (actual_tame_mark_basis_linear (covectorP (movingActualMark p) (z q))
      (fun i=>scalarPartial (fun x=>v x i) dy q)).symm)

theorem original_actual_tame_mark_readout_expression_order
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C : MovingInput→MaterialSmallMatrix)
    (z : MovingInput→MovingInput×MovingInput) (dy : MovingInput) :
    order (actualTameMarkReadoutExpression p d N C z dy)≤3 := by
  apply max_le
  · exact order_finSum_le _ _ _ (fun i=>
      (original_actual_tame_decoded_metric_expression_order p d N C i).trans (by decide))
  · apply order_finSum_le
    intro i
    change order (actualTameDecodedMetricExpression p d N C i)+1≤3
    have h := original_actual_tame_decoded_metric_expression_order p d N C i
    omega

private theorem tame_actual_mark_linear_reading_analytic
    (p : ChartParameters) (z : MovingInput→MovingInput×MovingInput)
    (q : MovingInput) (hm : AnalyticAt ℝ (movingActualMark p) (z q)) (hz : AnalyticAt ℝ z q)
    (w : MovingInput×MovingInput) :
    ContDiffAt ℝ ∞ (fun x=>fderiv ℝ (movingActualMark p) (z x) w) q := by
  let L : (MovingInput×MovingInput→L[ℝ]ℝ)→L[ℝ]ℝ :=
    ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) w
  exact ((L.analyticAt _).comp (hm.fderiv.comp hz)).contDiffAt.of_le le_top

theorem original_actual_tame_mark_readout_coefficients
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C : MovingInput→MaterialSmallMatrix)
    (z : MovingInput→MovingInput×MovingInput) (dy : MovingInput) (O : Set MovingInput)
    (hD : ∀ i,SmoothCoefficients O (actualTameDecodedMetricExpression p d N C i))
    (hz : ∀ q∈O,AnalyticAt ℝ z q)
    (hm : ∀ q∈O,AnalyticAt ℝ (movingActualMark p) (z q)) :
    SmoothCoefficients O (actualTameMarkReadoutExpression p d N C z dy) := by
  refine ⟨smoothCoefficients_finSum _ _ _ (fun i=>⟨?_,hD i⟩),
    smoothCoefficients_finSum _ _ _ (fun i=>⟨?_,hD i⟩)⟩
  · exact fun q hq=>(tame_actual_mark_linear_reading_analytic p z q (hm q hq) (hz q hq)
      (actualTameMarkBasis i,0)).contDiffWithinAt
  · exact fun q hq=>(tame_actual_mark_linear_reading_analytic p z q (hm q hq) (hz q hq)
      (0,actualTameMarkBasis i)).contDiffWithinAt

/-- The directional native expression really is the manuscript's
actual one-dimensional physical mark derivative on its angular line. -/
theorem original_actual_directional_mark_is_angular_line_readout
    (p : ChartParameters) (z : MovingInput→MovingInput×MovingInput)
    (v : MovingInput→FieldOffsets) (dy q : MovingInput)
    (hv : DifferentiableAt ℝ v q) :
    let line := fun s : ℝ=>q+s • dy
    actualNativeDirectionalMarkVariation p z v dy q =
      actualPhysicalMarkVariation p (z ∘ line) (fun s=>offsetDirection (v (line s))) 0 := by
  intro line
  have L : HasDerivAt line dy (0:ℝ) := by
    have H := ((hasDerivAt_id (0:ℝ)).smul_const dy).const_add q
    change HasDerivAt line (1 • dy) 0 at H
    simpa only [one_smul] using H
  have H := hv.hasFDerivAt.comp_hasDerivAt_of_eq 0 L (by simp [line])
  let A : FieldOffsets→L[ℝ]MovingInput := ContinuousLinearMap.inr ℝ Spacetime FieldOffsets
  have H' : HasDerivAt (fun s=>offsetDirection (v (line s))) (offsetDirection (fderiv ℝ v q dy)) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0 H
  have ex : (fun i=>scalarPartial (fun x=>v x i) dy q) = fderiv ℝ v q dy := by
    funext i
    let J : FieldOffsets→L[ℝ]ℝ := ContinuousLinearMap.proj i
    have e := (J.hasFDerivAt.comp q hv.hasFDerivAt).fderiv
    exact congrArg (fun T : MovingInput→L[ℝ]ℝ => T dy) e
  rw [actualPhysicalMarkVariation,H'.deriv,actualNativeDirectionalMarkVariation,ex]
  simp [line]

#print axioms original_actual_tame_mark_readout_expression_exact
#print axioms original_actual_tame_mark_readout_expression_order
#print axioms original_actual_tame_mark_readout_coefficients
#print axioms original_actual_directional_mark_is_angular_line_readout
end SAQG.Sections.Gravity.MaterialGramConnection
