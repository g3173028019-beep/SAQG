import Gravity.MaterialActualTameScalarCore
import Gravity.MaterialActualComputedCSmooth

/-! Exact expression for the same original metric right inverse:
half-trace, true curl current, two metric inverse matrices, covariant
tangent repair, and nine-row physical normal solve. No derivative of the
perturbation beyond order two occurs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open MaterialLinearExpression

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

abbrev MaterialMetricExpression (H : Type*) := MaterialLinearExpression H (Fin 4 × Fin 4)

def actualMetricJetSlots (h : H→MaterialSmallMatrix) (a : Fin 4×Fin 4) : H→ℝ :=
  fun x=>h x a.1 a.2

def actualMetricTraceExpression (C : H→MaterialSmallMatrix) : MaterialMetricExpression H :=
  .scale (fun _=>1/2) (finSum 4 fun i=>finSum 4 fun j=>.scale (fun x=>C x i j) (.slot (i,j)))

def actualMetricCurlRatio (d : Fin 4→H) (C : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (i : Fin 3) (q : H) : ℝ :=
  let Ω := actualMaterialDensityOmega d C Γ
  materialActualCurl (d 0) (d i.succ) (fun x=>Ω x 0) (fun x=>Ω x i.succ) q /
    materialCurlSquare (d 0) (fun j=>d j.succ) (fun x=>Ω x 0) (fun j x=>Ω x j.succ) q

def actualMetricCurrentExpression (d : Fin 4→H) (C : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (i : Fin 4) : MaterialMetricExpression H :=
  let Ω := actualMaterialDensityOmega d C Γ
  let P := fun j : Fin 3=>MaterialLinearExpression.scale (actualMetricCurlRatio d C Γ j)
    (actualMetricTraceExpression C)
  Fin.cases
    (finSum 3 fun j=>.add (.diff (d j.succ) (P j)) (.scale (fun x=>Ω x j.succ) (P j)))
    (fun j=>.scale (fun _=> -1) (.add (.diff (d 0) (P j)) (.scale (fun x=>Ω x 0) (P j)))) i

def actualMetricLoweredExpression (d : Fin 4→H) (C : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (i : Fin 4) : MaterialMetricExpression H :=
  finSum 4 fun j=>.scale (fun x=>(C x)⁻¹ i j) (actualMetricCurrentExpression d C Γ j)

def actualMetricRaisedExpression (d : Fin 4→H) (C g : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (i : Fin 4) : MaterialMetricExpression H :=
  finSum 4 fun j=>.scale (fun x=>(g x)⁻¹ i j) (actualMetricLoweredExpression d C Γ j)

def actualMetricCovariantExpression (d : Fin 4→H) (C : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (i j : Fin 4) : MaterialMetricExpression H :=
  .add (.diff (d i) (actualMetricLoweredExpression d C Γ j))
    (.scale (fun _=> -1) (finSum 4 fun k=>.scale (fun x=>Γ x k i j) (actualMetricLoweredExpression d C Γ k)))

def actualMetricResidualExpression (d : Fin 4→H) (C : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (i : Fin 9) : MaterialMetricExpression H :=
  let p := materialNineMetricPair i
  .add (.slot p) (.scale (fun _=> -1)
    (.add (actualMetricCovariantExpression d C Γ p.1 p.2) (actualMetricCovariantExpression d C Γ p.2 p.1)))

def actualMetricScalarLiftExpression (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3)
    (d : Fin 4→H) (N : H→Fin 9→Tangent) (C : H→MaterialSmallMatrix)
    (ell : Tangent→L[ℝ]ℝ) : MaterialMetricExpression H :=
  let g := actualMaterialGramArray κ F U Ui d
  let Γ := actualMaterialRaisedSymbols κ F U Ui d
  let M := fun x=>actualMaterialNineNormalMatrix κ F U Ui x d (N x)
  .add (finSum 4 fun j=>.scale (fun x=>ell (targetVelocity F U Ui (d j) x))
      (actualMetricRaisedExpression d C g Γ j))
    (finSum 9 fun j=>.scale (fun x=>ell (N x j)) (finSum 9 fun k=>
      .scale (fun x=>(M x)⁻¹ j k) (actualMetricResidualExpression d C Γ k)))

theorem actualMetricTraceExpression_eval (C h : H→MaterialSmallMatrix) (q : H) :
    eval (actualMetricJetSlots h) (actualMetricTraceExpression C) q =
      actualMaterialPrescribedHalfTrace C h q := by
  simp [actualMetricTraceExpression,eval,eval_finSum,actualMetricJetSlots,actualMaterialPrescribedHalfTrace,
    div_eq_mul_inv,mul_comm]

theorem actualMetricCurlPotentialExpression_eval (d : Fin 4→H) (C h : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (i : Fin 3) :
    eval (actualMetricJetSlots h) (.scale (actualMetricCurlRatio d C Γ i)
      (actualMetricTraceExpression C)) =
      materialCurlPotential (d 0) (fun j=>d j.succ)
        (fun x=>actualMaterialDensityOmega d C Γ x 0)
        (fun j x=>actualMaterialDensityOmega d C Γ x j.succ)
        (actualMaterialPrescribedHalfTrace C h) i := by
  funext q
  change actualMetricCurlRatio d C Γ i q * eval (actualMetricJetSlots h) (actualMetricTraceExpression C) q = _
  rw [actualMetricTraceExpression_eval]
  simp [actualMetricCurlRatio,materialCurlPotential,div_eq_mul_inv]
  ring

theorem actualMetricCurrentExpression_eval (d : Fin 4→H) (C h : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (i : Fin 4) :
    eval (actualMetricJetSlots h) (actualMetricCurrentExpression d C Γ i) =
      fun x=>actualMaterialCurlCurrent d C Γ (actualMaterialPrescribedHalfTrace C h) x i := by
  funext x
  cases i using Fin.cases with
  | zero =>
    simp only [actualMetricCurrentExpression,actualMaterialCurlCurrent,Fin.cases_zero,
      eval_finSum,eval]
    unfold materialCurlTemporalCurrent
    apply Finset.sum_congr rfl
    intro i _
    have P := actualMetricCurlPotentialExpression_eval d C h Γ i
    simp only [eval] at P
    rw [P,congrFun P x]
    rfl
  | succ i =>
    simp only [actualMetricCurrentExpression,actualMaterialCurlCurrent,Fin.cases_succ,eval]
    have P := actualMetricCurlPotentialExpression_eval d C h Γ i
    simp only [eval] at P
    rw [P,congrFun P x]
    simp [materialCurlSpatialCurrent,materialDensityDerivative]

theorem actualMetricLoweredExpression_eval (d : Fin 4→H) (C h : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (i : Fin 4) :
    eval (actualMetricJetSlots h) (actualMetricLoweredExpression d C Γ i) =
      fun x=>actualMaterialScalarLift d C Γ (actualMaterialPrescribedHalfTrace C h) x i := by
  funext x
  simp only [actualMetricLoweredExpression,eval_finSum,eval,actualMetricCurrentExpression_eval,
    actualMaterialScalarLift,actualMaterialLoweredXi,Matrix.mulVec,dotProduct]

theorem actualMetricRaisedExpression_eval
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H) (C h : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (i : Fin 4) (x : H) :
    eval (actualMetricJetSlots h) (actualMetricRaisedExpression d C
      (actualMaterialGramArray κ F U Ui d) Γ i) x =
      actualMaterialRaisedTangent κ F U Ui d
        (actualMaterialScalarLift d C Γ (actualMaterialPrescribedHalfTrace C h)) x i := by
  simp only [actualMetricRaisedExpression,eval_finSum,eval,actualMetricLoweredExpression_eval,
    actualMaterialRaisedTangent,actualMaterialLoweredXi,Matrix.mulVec,dotProduct]

theorem actualMetricCovariantExpression_eval (d : Fin 4→H) (C h : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (i j : Fin 4) (x : H) :
    eval (actualMetricJetSlots h) (actualMetricCovariantExpression d C Γ i j) x =
      actualMaterialXiCovariant d Γ
        (actualMaterialScalarLift d C Γ (actualMaterialPrescribedHalfTrace C h)) x i j := by
  simp only [actualMetricCovariantExpression,eval,eval_finSum,actualMetricLoweredExpression_eval,
    actualMaterialXiCovariant,neg_one_mul,sub_eq_add_neg]

theorem original_actual_metric_lift_expression_exact
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (C h : H→MaterialSmallMatrix) (ell : Tangent→L[ℝ]ℝ)
    (q : H) (hg : ∀ᶠ x in 𝓝 q,(actualMaterialGramArray κ F U Ui d x).det≠0) :
    eval (actualMetricJetSlots h) (actualMetricScalarLiftExpression κ F U Ui d N C ell) q =
      ell (actualMaterialLocalMetricTest κ F U Ui d N C h q) := by
  let Γ := actualMaterialRaisedSymbols κ F U Ui d
  let X := actualMaterialScalarLift d C Γ (actualMaterialPrescribedHalfTrace C h)
  let ξ := actualMaterialRaisedTangent κ F U Ui d X
  let M := fun x=>actualMaterialNineNormalMatrix κ F U Ui x d (N x)
  have r (i : Fin 9) :
      eval (actualMetricJetSlots h) (actualMetricResidualExpression d C Γ i) q =
      h q (materialNineMetricPair i).1 (materialNineMetricPair i).2 -
      materialTangentMetricVariation κ F U Ui d ξ
        (materialNineMetricPair i).1 (materialNineMetricPair i).2 q := by
    simp only [actualMetricResidualExpression,eval,actualMetricCovariantExpression_eval,
      actualMetricJetSlots,neg_one_mul,sub_eq_add_neg]
    rw [original_actual_material_tangent_variation_from_raised_symbols κ F U Ui d X hg]
  let g := actualMaterialGramArray κ F U Ui d
  let es := fun j=>actualMetricRaisedExpression d C g Γ j
  let er := fun k=>actualMetricResidualExpression d C Γ k
  have hT : (∑ j,ell (targetVelocity F U Ui (d j) q)*eval (actualMetricJetSlots h) (es j) q)=
      ell (∑ j,ξ q j • targetVelocity F U Ui (d j) q) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ell (targetVelocity F U Ui (d j) q)*
      eval (actualMetricJetSlots h) (actualMetricRaisedExpression d C g Γ j) q = _
    rw [actualMetricRaisedExpression_eval, map_smul,smul_eq_mul]
    exact mul_comm _ _
  let R := fun k : Fin 9=>h q (materialNineMetricPair k).1 (materialNineMetricPair k).2-
    materialTangentMetricVariation κ F U Ui d ξ (materialNineMetricPair k).1 (materialNineMetricPair k).2 q
  have hN : (∑ j,ell (N q j)*(∑ k,(M q)⁻¹ j k*eval (actualMetricJetSlots h) (er k) q)) =
      ell (actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h q) := by
    change _=ell (∑ j,((M q)⁻¹ *ᵥ R) j • N q j)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have rr (k : Fin 9) : eval (actualMetricJetSlots h) (er k) q=R k := r k
    simp only [rr,map_smul,smul_eq_mul,Matrix.mulVec,dotProduct]
    exact mul_comm _ _
  have S : eval (actualMetricJetSlots h) (actualMetricScalarLiftExpression κ F U Ui d N C ell) q =
      (∑ j,ell (targetVelocity F U Ui (d j) q)*eval (actualMetricJetSlots h) (es j) q)+
      (∑ j,ell (N q j)*(∑ k,(M q)⁻¹ j k*eval (actualMetricJetSlots h) (er k) q)) := by
    unfold actualMetricScalarLiftExpression
    simp only [eval,eval_finSum]
    rfl
  exact S.trans ((congrArg₂ (·+·) hT hN).trans
    (map_add ell (∑ j,ξ q j • targetVelocity F U Ui (d j) q)
      (actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h q)).symm)

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in

private theorem actualMetricTraceExpression_order (C : H→MaterialSmallMatrix) :
    order (actualMetricTraceExpression C)≤0 := by
  exact order_finSum_le _ _ _ (fun i=>order_finSum_le _ _ _ (fun j=>le_rfl))

private theorem actualMetricCurrentExpression_order (d : Fin 4→H) (C : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (i : Fin 4) : order (actualMetricCurrentExpression d C Γ i)≤1 := by
  have h0 := actualMetricTraceExpression_order C
  have h1 : order (actualMetricTraceExpression C)+1≤1 := by omega
  cases i using Fin.cases with
  | zero => exact order_finSum_le _ _ _ (fun i=>max_le h1 (h0.trans (by decide)))
  | succ j => exact max_le h1 (h0.trans (by decide))

private theorem actualMetricLoweredExpression_order (d : Fin 4→H) (C : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (i : Fin 4) : order (actualMetricLoweredExpression d C Γ i)≤1 :=
  order_finSum_le _ _ _ (actualMetricCurrentExpression_order d C Γ)

private theorem actualMetricCovariantExpression_order (d : Fin 4→H) (C : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (i j : Fin 4) : order (actualMetricCovariantExpression d C Γ i j)≤2 := by
  have h := actualMetricLoweredExpression_order d C Γ j
  apply max_le
  · change order (actualMetricLoweredExpression d C Γ j)+1≤2
    omega
  · exact order_finSum_le _ _ _ (fun k=>(actualMetricLoweredExpression_order d C Γ k).trans (by decide))

theorem original_actual_metric_lift_expression_order (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3)
    (d : Fin 4→H) (N : H→Fin 9→Tangent) (C : H→MaterialSmallMatrix) (ell : Tangent→L[ℝ]ℝ) :
    order (actualMetricScalarLiftExpression κ F U Ui d N C ell)≤2 := by
  apply max_le
  · exact order_finSum_le _ _ _ (fun i=>order_finSum_le _ _ _ (fun k=>
      (actualMetricLoweredExpression_order d C _ k).trans (by decide)))
  · exact order_finSum_le _ _ _ (fun j=>order_finSum_le _ _ _ (fun k=>max_le (Nat.zero_le _)
    (max_le (actualMetricCovariantExpression_order d C _ _ _) (actualMetricCovariantExpression_order d C _ _ _))))

#print axioms original_actual_metric_lift_expression_exact
#print axioms original_actual_metric_lift_expression_order
end SAQG.Sections.Gravity.MaterialGramConnection
