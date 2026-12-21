import Gravity.MaterialActualTameNativeAxial

/-! Same-source metric and mark lift at identity axial coordinates:
the displayed m−DM[Y₀] and the actual two-by-two cofactor do not
increase the three-derivative perturbation loss of the native mark. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open MaterialLinearExpression

namespace MaterialLinearExpression
variable {H I J : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def relabel (f : I→J) : MaterialLinearExpression H I→MaterialLinearExpression H J
  | .zero => .zero
  | .slot i => .slot (f i)
  | .add A B => .add (relabel f A) (relabel f B)
  | .scale a A => .scale a (relabel f A)
  | .diff d A => .diff d (relabel f A)

theorem eval_relabel (f : I→J) (v : J→H→ℝ) (A : MaterialLinearExpression H I) :
    eval v (relabel f A)=eval (v ∘ f) A := by
  induction A <;> simp [relabel, eval, *]

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
theorem order_relabel (f : I→J) (A : MaterialLinearExpression H I) :
    order (relabel f A)=order A := by
  induction A <;> simp [relabel, order, *]

theorem smoothCoefficients_relabel (f : I→J) (A : MaterialLinearExpression H I)
    {O : Set H} (h : SmoothCoefficients O A) :
    SmoothCoefficients O (relabel f A) := by
  induction A with
  | zero => exact True.intro
  | slot i => exact True.intro
  | add A B ha hb => exact ⟨ha h.1,hb h.2⟩
  | scale a A ha => exact ⟨h.1,ha h.2⟩
  | diff d A ha => exact ha h
end MaterialLinearExpression

abbrev MaterialJointExpression := MaterialLinearExpression MovingInput (Option (Fin 4×Fin 4))

def actualJointMetricMarkSlots (h : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ) :
    Option (Fin 4×Fin 4)→MovingInput→ℝ :=
  fun i=>Option.elim i m (actualMetricJetSlots h)

def actualTameNativeJointLift (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C h : MovingInput→MaterialSmallMatrix)
    (m : MovingInput→ℝ) (z : MovingInput→MovingInput×MovingInput)
    (dy : MovingInput) (Xt Xz : MovingInput→MovingInput) (q : MovingInput) : MovingInput :=
  let V := actualDecodedMaterialMetricTest p d N C h
  let w := fun x=>m x-actualNativeDirectionalMarkVariation p z V dy x
  offsetDirection (V q)+actualTameNativeAxialCorrection p z dy Xt Xz w q

def actualTameNativeAxialProjectedCoefficient (p : ChartParameters) (z : MovingInput→MovingInput×MovingInput)
    (dy : MovingInput) (Xt Xz : MovingInput→MovingInput) (ell : MovingInput→L[ℝ]ℝ)
    (q : MovingInput) : ℝ :=
  actualTameNativeAxialT p z dy Xt Xz q * ell (Xt q) +
  actualTameNativeAxialZ p z dy Xt Xz q * ell (Xz q)

private def nativeJointComposition (S : Fin 13→ℝ)
    (V : Fin 13→MaterialMetricExpression MovingInput) (A : MaterialMetricExpression MovingInput)
    (b : MovingInput→ℝ) : MaterialJointExpression :=
  .add (finSum 13 fun j=>.scale (fun _=>S j) (relabel some (V j)))
    (.scale b (.add (.slot none) (.scale (fun _=> -1) (relabel some A))))

def actualTameNativeJointExpression (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C : MovingInput→MaterialSmallMatrix)
    (z : MovingInput→MovingInput×MovingInput) (dy : MovingInput)
    (Xt Xz : MovingInput→MovingInput) (ell : MovingInput→L[ℝ]ℝ) : MaterialJointExpression :=
  nativeJointComposition (fun i=>ell (actualTameMarkBasis i))
    (actualTameDecodedMetricExpression p d N C) (actualTameMarkReadoutExpression p d N C z dy)
    (actualTameNativeAxialProjectedCoefficient p z dy Xt Xz ell)

private theorem nativeJointComposition_eval (S : Fin 13→ℝ)
    (V : Fin 13→MaterialMetricExpression MovingInput) (A : MaterialMetricExpression MovingInput)
    (b : MovingInput→ℝ) (q : MovingInput) (h : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ)
    (v : FieldOffsets) (u : ℝ) (he : ∀ i,eval (actualMetricJetSlots h) (V i) q=v i)
    (hm : eval (actualMetricJetSlots h) A q=u) :
    eval (actualJointMetricMarkSlots h m) (nativeJointComposition S V A b) q =
      (∑ i,S i*v i)+b q*(m q-u) := by
  simp only [nativeJointComposition,eval,eval_finSum,eval_relabel,
    show actualJointMetricMarkSlots h m ∘ some=actualMetricJetSlots h from rfl,
    show actualJointMetricMarkSlots h m none=m from rfl,he,hm,neg_one_mul,sub_eq_add_neg]

theorem original_actual_tame_native_joint_expression_exact
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C h : MovingInput→MaterialSmallMatrix)
    (m : MovingInput→ℝ) (z : MovingInput→MovingInput×MovingInput)
    (dy : MovingInput) (Xt Xz : MovingInput→MovingInput) (ell : MovingInput→L[ℝ]ℝ)
    {O : Set MovingInput} (hO : IsOpen O)
    (gRank : ∀ q∈O,(actualMaterialGramArray p.κ (movingLaboratory p) (movingU p) (movingInv p) d q).det≠0) :
    EqOn (eval (actualJointMetricMarkSlots h m) (actualTameNativeJointExpression p d N C z dy Xt Xz ell))
      (fun q=>ell (actualTameNativeJointLift p d N C h m z dy Xt Xz q)) O := by
  intro q hq
  let V := actualDecodedMaterialMetricTest p d N C h
  let w := fun x=>m x-actualNativeDirectionalMarkVariation p z V dy x
  let b := actualTameNativeAxialProjectedCoefficient p z dy Xt Xz ell
  have ng : ∀ᶠ x in 𝓝 q,x∈O := hO.mem_nhds hq
  have he (i : Fin 13) := original_actual_tame_decoded_metric_expression_exact p d N C h q
    (ng.mono fun y hy=>gRank y hy) i
  have hm := original_actual_tame_mark_readout_expression_exact p d N C h z dy hO gRank hq
  have el : eval (actualJointMetricMarkSlots h m) (actualTameNativeJointExpression p d N C z dy Xt Xz ell) q =
      (∑ i,ell (actualTameMarkBasis i)*V q i)+b q*w q :=
    nativeJointComposition_eval _ _ _ b q h m (V q)
      (actualNativeDirectionalMarkVariation p z V dy q) he hm
  have a : b q*w q=ell (actualTameNativeAxialCorrection p z dy Xt Xz w q) := by
    simp only [b,actualTameNativeAxialProjectedCoefficient,actualTameNativeAxialCorrection,
      map_add,map_smul,smul_eq_mul]
    ring
  exact el.trans ((congrArg₂ (·+·) (actual_tame_mark_basis_linear ell (V q)).symm a).trans
    (map_add ell _ _).symm)

theorem original_actual_tame_native_joint_expression_order
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C : MovingInput→MaterialSmallMatrix)
    (z : MovingInput→MovingInput×MovingInput) (dy : MovingInput)
    (Xt Xz : MovingInput→MovingInput) (ell : MovingInput→L[ℝ]ℝ) :
    order (actualTameNativeJointExpression p d N C z dy Xt Xz ell)≤3 := by
  apply max_le
  · apply order_finSum_le
    intro i
    change order (relabel some (actualTameDecodedMetricExpression p d N C i))≤3
    rw [order_relabel]
    exact (original_actual_tame_decoded_metric_expression_order p d N C i).trans (by decide)
  · change max 0 (order (relabel some (actualTameMarkReadoutExpression p d N C z dy)))≤3
    rw [order_relabel]
    exact max_le (Nat.zero_le _) (original_actual_tame_mark_readout_expression_order p d N C z dy)

theorem original_actual_tame_native_joint_coefficients
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C : MovingInput→MaterialSmallMatrix)
    (z : MovingInput→MovingInput×MovingInput) (dy : MovingInput)
    (Xt Xz : MovingInput→MovingInput) (ell : MovingInput→L[ℝ]ℝ) (O : Set MovingInput)
    (hD : ∀ i,SmoothCoefficients O (actualTameDecodedMetricExpression p d N C i))
    (hM : SmoothCoefficients O (actualTameMarkReadoutExpression p d N C z dy))
    (hz : ∀ q∈O,ContDiffAt ℝ ∞ z q)
    (hm : ∀ q∈O,ContDiffAt ℝ ∞ (movingActualMark p) (z q))
    (ht : ∀ q∈O,ContDiffAt ℝ ∞ Xt q) (hx : ∀ q∈O,ContDiffAt ℝ ∞ Xz q)
    (rank : ∀ q∈O,actualTameNativeAxialDet p z dy Xt Xz q≠0) :
    SmoothCoefficients O (actualTameNativeJointExpression p d N C z dy Xt Xz ell) := by
  have A : ContDiffOn ℝ ∞ (actualTameNativeAxialProjectedCoefficient p z dy Xt Xz ell) O := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := original_actual_tame_native_axial_smooth p z dy Xt Xz q
      (hm q hq) (hz q hq) (ht q hq) (hx q hq) (rank q hq)
    have t := ell.contDiff.contDiffAt.comp q (ht q hq)
    have x := ell.contDiff.contDiffAt.comp q (hx q hq)
    exact ((h₁.mul t).add (h₂.mul x)).contDiffWithinAt
  exact ⟨smoothCoefficients_finSum _ _ _ (fun i=>
      ⟨contDiffOn_const,smoothCoefficients_relabel some _ (hD i)⟩),
    ⟨A,⟨True.intro,⟨contDiffOn_const,smoothCoefficients_relabel some _ hM⟩⟩⟩⟩

#print axioms original_actual_tame_native_joint_expression_exact
#print axioms original_actual_tame_native_joint_expression_order
#print axioms original_actual_tame_native_joint_coefficients
end SAQG.Sections.Gravity.MaterialGramConnection
