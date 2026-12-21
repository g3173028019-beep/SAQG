import Gravity.Section09MovingResponse

/-! Germ locality of the donor's actual correction. Target increments
can be cut off first; the native displacement then vanishes on the
exterior of the two transported supports, with no derivative of an
output weight inserted into the correction. -/
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open MaterialLinearExpression
variable {H I : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem eval_germ (T : MaterialLinearExpression H I) (v w : I→H→ℝ) (q : H)
    (E : ∀ i,v i=ᶠ[𝓝 q] w i) : eval v T=ᶠ[𝓝 q] eval w T := by
  induction T with
  | zero=>exact Filter.EventuallyEq.rfl
  | slot i=>exact E i
  | add A B ha hb=>exact ha.add hb
  | scale f A ha=>exact Filter.EventuallyEq.rfl.mul ha
  | diff d A ha=>
    filter_upwards [ha.eventuallyEq_nhds] with x hx
    exact congrArg (fun F : H→L[ℝ]ℝ=>F d) hx.fderiv_eq

private theorem eval_zero_slots (T : MaterialLinearExpression H I) :
    eval (fun _=>0) T=(0:H→ℝ) := by
  induction T with
  | zero=>rfl
  | slot _=>rfl
  | add A B ha hb=>funext x; simp [eval,ha,hb]
  | scale f A ha=>funext x; simp [eval,ha]
  | diff d A ha=>funext x; simp [eval,ha,scalarPartial]

namespace Site
variable {L : Site H} {O : Set H} {q : H}

theorem Valid.offset_congr_germ (a : L.Valid O) (hq : q∈O)
    {h k : H→MaterialSmallMatrix} (E : h=ᶠ[𝓝 q] k) :
    L.offset h=ᶠ[𝓝 q] L.offset k := by
  filter_upwards [a.1.mem_nhds hq,E.eventuallyEq_nhds] with x hx Ex
  change actualMovingRegisteredOffset L.p L.X L.d L.N h x=_
  simp only [actualMovingRegisteredOffset_is_offsetCoordinates]
  apply congrArg offsetDirection
  funext j
  let T := actualMovingRegisteredDecodedMetricExpression L.p L.X L.d L.N j
  have W := eval_germ T (actualMetricJetSlots h) (actualMetricJetSlots k) x
    (fun i=>Ex.fun_comp (fun A : MaterialSmallMatrix => A i.1 i.2))
  have F := original_actual_moving_registered_decoded_metric_expression_exact L.p L.X L.d L.N h x (a.gram hx) j
  have G := original_actual_moving_registered_decoded_metric_expression_exact L.p L.X L.d L.N k x (a.gram hx) j
  exact F.symm.trans (W.eq_of_nhds.trans G)

theorem Valid.offset_zero_germ (a : L.Valid O) (hq : q∈O) :
    L.offset (0:H→MaterialSmallMatrix)=ᶠ[𝓝 q] 0 := by
  filter_upwards [a.1.mem_nhds hq] with x hx
  have E (j : Fin 13) : actualMovingRegisteredOffsetCoordinates L.p L.X L.d L.N 0 x j=0 := by
    rw [←original_actual_moving_registered_decoded_metric_expression_exact L.p L.X L.d L.N 0 x (a.gram hx) j]
    change eval (fun _=>0) (actualMovingRegisteredDecodedMetricExpression L.p L.X L.d L.N j) x=0
    rw [eval_zero_slots]
    rfl
  change actualMovingRegisteredOffset L.p L.X L.d L.N 0 x=0
  rw [actualMovingRegisteredOffset_is_offsetCoordinates]
  have V : actualMovingRegisteredOffsetCoordinates L.p L.X L.d L.N 0 x=0 := funext E
  change offsetDirection (actualMovingRegisteredOffsetCoordinates L.p L.X L.d L.N 0 x)=0
  rw [V]
  rfl

private theorem movingMark_response_congr_germ {L : Site H} {q : H}
    {W Z : H→MovingInput} (E : W=ᶠ[𝓝 q] Z) :
    actualMovingMarkResponse L.p L.X W (L.d 3)=ᶠ[𝓝 q]
      actualMovingMarkResponse L.p L.X Z (L.d 3) := by
  filter_upwards [E.eventuallyEq_nhds] with x hx
  unfold actualMovingMarkResponse
  rw [hx.eq_of_nhds,hx.fderiv_eq]

theorem Valid.deficit_congr_germ (a : L.Valid O) (hq : q∈O)
    {h k : H→MaterialSmallMatrix} {m n : H→ℝ}
    (E : h=ᶠ[𝓝 q] k) (F : m=ᶠ[𝓝 q] n) :
    L.deficit h m=ᶠ[𝓝 q] L.deficit k n :=
  F.sub (movingMark_response_congr_germ (a.offset_congr_germ hq E))

theorem Valid.shift_congr_germ (a : L.Valid O) (hq : q∈O)
    {h k : H→MaterialSmallMatrix} {m n : H→ℝ}
    (E : h=ᶠ[𝓝 q] k) (F : m=ᶠ[𝓝 q] n) :
    L.shift h m=ᶠ[𝓝 q] L.shift k n := by
  filter_upwards [a.deficit_congr_germ hq E F] with x hx
  funext i
  exact congrArg (actualMovingMarkAxialFactor L.p L.X L.d x i*·) hx

theorem Valid.correction_congr_germ (a : L.Valid O) (hq : q∈O)
    {h k : H→MaterialSmallMatrix} {m n : H→ℝ}
    (E : h=ᶠ[𝓝 q] k) (F : m=ᶠ[𝓝 q] n) :
    L.correction h m=ᶠ[𝓝 q] L.correction k n := by
  filter_upwards [a.offset_congr_germ hq E,a.deficit_congr_germ hq E F] with x hx hδ
  change L.offset h x + actualMovingMarkAxialDisplacement L.p L.X L.d (L.deficit h m) x =
    L.offset k x + actualMovingMarkAxialDisplacement L.p L.X L.d (L.deficit k n) x
  unfold actualMovingMarkAxialDisplacement
  simp only [hx,hδ]

theorem Valid.zero_supported_correction (a : L.Valid O) (hq : q∈O)
    {h : H→MaterialSmallMatrix} {m : H→ℝ} (E : h=ᶠ[𝓝 q] 0) (F : m=ᶠ[𝓝 q] 0) :
    (L.correction h m=ᶠ[𝓝 q] 0) ∧ (L.shift h m=ᶠ[𝓝 q] 0) := by
  have H := (a.offset_congr_germ hq E).trans (a.offset_zero_germ hq)
  have ψ := movingMark_response_congr_germ (L:=L) H
  have z : L.deficit h m=ᶠ[𝓝 q] 0 := by
    filter_upwards [F,ψ] with x M P
    change m x-actualMovingMarkResponse L.p L.X (L.offset h) (L.d 3) x=0
    rw [M,P]
    simp [actualMovingMarkResponse]
  refine ⟨?_,?_⟩
  · filter_upwards [H,z] with x hx hδ
    change L.offset h x+actualMovingMarkAxialDisplacement L.p L.X L.d (L.deficit h m) x=0
    simp [actualMovingMarkAxialDisplacement,hx,hδ]
  · filter_upwards [z] with x hx
    funext i
    change actualMovingMarkAxialFactor L.p L.X L.d x i*L.deficit h m x=0
    rw [hx]
    change _ * (0:ℝ)=0
    exact mul_zero _

#print axioms Valid.offset_congr_germ
#print axioms Valid.correction_congr_germ
#print axioms Valid.zero_supported_correction
end Site
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9
