import Gravity.Section09ActualCorrectionMovingLift
import Gravity.Section09TransportedBlend

/-! All four actual forward-coordinate correction outputs. The exterior
metric receives u + L_ξ e, the chart receives Dφ·ξ, and only the
exterior metric differentiates ξ one additional time. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Matrix Filter
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open MaterialLinearExpression
variable {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev NativeCorrectionExpr (H : Type*) := MaterialLinearExpression H (Option (Fin 4×Fin 4))

def actualMovingCorrectionSlots (h : H→MaterialSmallMatrix) (m : H→ℝ) :
    Option (Fin 4×Fin 4)→H→ℝ :=
  fun j=>Option.elim j m (actualMetricJetSlots h)

def actualMovingCorrectionResidualExpression (p : ChartParameters) (X : H→MovingInput)
    (d : Fin 4→H) (R : Fin 9→Tangent) : NativeCorrectionExpr H :=
  .add (.slot none) (.scale (fun _=> -1) (relabel some (actualMovingMarkReadoutExpression p X d R)))

def actualMovingCorrectionAxialExpression (p : ChartParameters) (X : H→MovingInput)
    (d : Fin 4→H) (R : Fin 9→Tangent) (ζ : H→ℝ) (i : Fin 4) : NativeCorrectionExpr H :=
  .scale (fun x=>ζ x*actualMovingMarkAxialFactor p X d x i)
    (actualMovingCorrectionResidualExpression p X d R)

def actualMovingCorrectionXExpression (p : ChartParameters) (X : H→MovingInput)
    (d : Fin 4→H) (R : Fin 9→Tangent) (η : H→ℝ) (ell : MovingInput→L[ℝ]ℝ) :
    NativeCorrectionExpr H :=
  .scale η (.add
    (finSum 13 fun i=>.scale (fun _=>ell (actualTameMarkBasis i))
      (relabel some (actualMovingDecodedMetricExpression p X d R i)))
    (finSum 4 fun i=>.scale (fun x=>ell (fderiv ℝ X x (d i)))
      (actualMovingCorrectionAxialExpression p X d R (fun _=>1) i)))

def actualMovingCorrectionChartExpression (p : ChartParameters) (X : H→MovingInput)
    (φ : H→F) (d : Fin 4→H) (R : Fin 9→Tangent) (ζ : H→ℝ) (ell : F→L[ℝ]ℝ) :
    NativeCorrectionExpr H :=
  finSum 4 fun i=>.scale (fun x=>ell (fderiv ℝ φ x (d i)))
    (actualMovingCorrectionAxialExpression p X d R ζ i)

def actualMovingCorrectionExteriorExpression (p : ChartParameters) (X : H→MovingInput)
    (e : H→MaterialSmallMatrix) (d : Fin 4→H) (R : Fin 9→Tangent) (ζ : H→ℝ)
    (i j : Fin 4) : NativeCorrectionExpr H :=
  let ξ := actualMovingCorrectionAxialExpression p X d R ζ
  .add (.slot (some (i,j))) (finSum 4 fun k=>.add
    (.scale (fun x=>fderiv ℝ (fun q=>e q i j) x (d k)) (ξ k))
    (.add (.scale (fun q=>e q k j) (.diff (d i) (ξ k)))
          (.scale (fun q=>e q i k) (.diff (d j) (ξ k)))))

theorem original_actual_moving_correction_axial_expression_order
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) (R : Fin 9→Tangent)
    (ζ : H→ℝ) (i : Fin 4) :
    order (actualMovingCorrectionAxialExpression p X d R ζ i)≤3 := by
  change max 0 (order (relabel some (actualMovingMarkReadoutExpression p X d R)))≤3
  rw [order_relabel]
  exact max_le (by decide) (original_actual_moving_mark_readout_expression_order p X d R)

theorem original_actual_moving_correction_x_expression_order
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) (R : Fin 9→Tangent)
    (η : H→ℝ) (ell : MovingInput→L[ℝ]ℝ) :
    order (actualMovingCorrectionXExpression p X d R η ell)≤3 := by
  apply max_le
  · apply order_finSum_le
    intro i
    change order (relabel some (actualMovingDecodedMetricExpression p X d R i))≤3
    rw [order_relabel]
    exact (original_actual_moving_decoded_metric_expression_order p X d R i).trans (by decide)
  · exact order_finSum_le _ _ _ (fun i=>
      original_actual_moving_correction_axial_expression_order p X d R (fun _=>1) i)

theorem original_actual_moving_correction_chart_expression_order
    (p : ChartParameters) (X : H→MovingInput) (φ : H→F) (d : Fin 4→H)
    (R : Fin 9→Tangent) (ζ : H→ℝ) (ell : F→L[ℝ]ℝ) :
    order (actualMovingCorrectionChartExpression p X φ d R ζ ell)≤3 :=
  order_finSum_le _ _ _ (fun i=>original_actual_moving_correction_axial_expression_order p X d R ζ i)

theorem original_actual_moving_correction_exterior_expression_order
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) (R : Fin 9→Tangent)
    (e : H→MaterialSmallMatrix) (ζ : H→ℝ) (i j : Fin 4) :
    order (actualMovingCorrectionExteriorExpression p X e d R ζ i j)≤4 := by
  apply max_le (Nat.zero_le _)
  apply order_finSum_le
  intro k
  have A := original_actual_moving_correction_axial_expression_order p X d R ζ k
  exact max_le (A.trans (by decide)) (max_le (Nat.succ_le_succ A) (Nat.succ_le_succ A))

theorem original_actual_moving_correction_axial_expression_exact
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H)
    (R : Fin 9→Tangent) (h : H→MaterialSmallMatrix) (m ζ : H→ℝ)
    {O : Set H} (hO : IsOpen O)
    (hg : ∀ x∈O,(actualMaterialGramArray p.κ (movingLaboratory p∘X)
      (movingU p∘X) (movingInv p∘X) d x).det≠0)
    (hv : ∀ x∈O,DifferentiableAt ℝ (actualMovingMetricOffsetCoordinates p X d R h) x)
    (i : Fin 4) :
    let w := fun x=>m x-actualMovingMarkResponse p X
      (fun y=>offsetDirection (actualMovingMetricOffsetCoordinates p X d R h y)) (d 3) x
    EqOn (eval (actualMovingCorrectionSlots h m) (actualMovingCorrectionAxialExpression p X d R ζ i))
      (fun x=>ζ x*actualMovingMarkAxialFactor p X d x i*w x) O := by
  intro w x hx
  have K : actualMovingCorrectionSlots h m ∘ some=actualMetricJetSlots h := rfl
  simp only [actualMovingCorrectionAxialExpression,actualMovingCorrectionResidualExpression,eval,eval_relabel,K,
    show actualMovingCorrectionSlots h m none=m from rfl,neg_one_mul]
  rw [original_actual_moving_mark_readout_expression_exact p X d R h hO hx hg (hv x hx)]
  rfl

attribute [local irreducible] actualMovingDecodedMetricExpression actualMovingCorrectionAxialExpression
  actualMovingMetricOffsetCoordinates actualMovingMarkResponse

theorem original_actual_moving_correction_x_expression_exact
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H)
    (R : Fin 9→Tangent) (h : H→MaterialSmallMatrix) (m η : H→ℝ) (ell : MovingInput→L[ℝ]ℝ)
    {O : Set H} (hO : IsOpen O)
    (hg : ∀ x∈O,(actualMaterialGramArray p.κ (movingLaboratory p∘X)
      (movingU p∘X) (movingInv p∘X) d x).det≠0)
    (hv : ∀ x∈O,DifferentiableAt ℝ (actualMovingMetricOffsetCoordinates p X d R h) x) :
    let V := fun x=>offsetDirection (actualMovingMetricOffsetCoordinates p X d R h x)
    let w := fun x=>m x-actualMovingMarkResponse p X V (d 3) x
    EqOn (eval (actualMovingCorrectionSlots h m) (actualMovingCorrectionXExpression p X d R η ell))
      (fun x=>ell (η x • (V x+actualMovingMarkAxialDisplacement p X d w x))) O := by
  intro V w x hx
  have g : ∀ᶠ y in 𝓝 x,(actualMaterialGramArray p.κ (movingLaboratory p∘X)
      (movingU p∘X) (movingInv p∘X) d y).det≠0 := by
    filter_upwards [show ∀ᶠ y in 𝓝 x,y∈O from hO.mem_nhds hx] with y hy using hg y hy
  have K : actualMovingCorrectionSlots h m ∘ some=actualMetricJetSlots h := rfl
  let ξ := fun x i=>actualMovingMarkAxialFactor p X d x i*w x
  simp only [actualMovingCorrectionXExpression,eval_finSum,eval,eval_relabel,K,
    original_actual_moving_decoded_metric_expression_exact p X d R h x g,
    original_actual_moving_correction_axial_expression_exact p X d R h m (fun _=>1) hO hg hv _ hx,
    one_mul,map_smul,map_add,smul_eq_mul]
  rw [actual_tame_mark_basis_linear,original_moving_native_axial_is_tangent p X d w x]
  apply congrArg (fun b : ℝ=>η x*((∑ i,ell (actualTameMarkBasis i)*
    actualMovingMetricOffsetCoordinates p X d R h x i)+b))
  simp only [materialAxialVelocity,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change ell (fderiv ℝ X x (d i))*ξ x i=ξ x i*ell (fderiv ℝ X x (d i))
  exact mul_comm _ _

theorem original_actual_moving_correction_chart_expression_exact
    (p : ChartParameters) (X : H→MovingInput) (φ : H→F) (d : Fin 4→H)
    (R : Fin 9→Tangent) (h : H→MaterialSmallMatrix) (m ζ : H→ℝ) (ell : F→L[ℝ]ℝ)
    {O : Set H} (hO : IsOpen O)
    (hg : ∀ x∈O,(actualMaterialGramArray p.κ (movingLaboratory p∘X)
      (movingU p∘X) (movingInv p∘X) d x).det≠0)
    (hv : ∀ x∈O,DifferentiableAt ℝ (actualMovingMetricOffsetCoordinates p X d R h) x) :
    let w := fun x=>m x-actualMovingMarkResponse p X
      (fun y=>offsetDirection (actualMovingMetricOffsetCoordinates p X d R h y)) (d 3) x
    let ξ := fun x i=>ζ x*actualMovingMarkAxialFactor p X d x i*w x
    EqOn (eval (actualMovingCorrectionSlots h m) (actualMovingCorrectionChartExpression p X φ d R ζ ell))
      (fun x=>ell (fderiv ℝ φ x (materialAxialVelocity d ξ x))) O := by
  intro w ξ x hx
  simp only [actualMovingCorrectionChartExpression,eval_finSum,eval,
    original_actual_moving_correction_axial_expression_exact p X d R h m ζ hO hg hv _ hx,
    materialAxialVelocity,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change _=ξ x i * ell (fderiv ℝ φ x (d i))
  rw [mul_comm]

theorem original_actual_moving_correction_exterior_expression_exact
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H)
    (R : Fin 9→Tangent) (h e : H→MaterialSmallMatrix) (m ζ : H→ℝ) (i j : Fin 4)
    {O : Set H} (hO : IsOpen O)
    (hg : ∀ x∈O,(actualMaterialGramArray p.κ (movingLaboratory p∘X)
      (movingU p∘X) (movingInv p∘X) d x).det≠0)
    (hv : ∀ x∈O,DifferentiableAt ℝ (actualMovingMetricOffsetCoordinates p X d R h) x) :
    let w := fun x=>m x-actualMovingMarkResponse p X
      (fun y=>offsetDirection (actualMovingMetricOffsetCoordinates p X d R h y)) (d 3) x
    let ξ := fun x i=>ζ x*actualMovingMarkAxialFactor p X d x i*w x
    EqOn (eval (actualMovingCorrectionSlots h m) (actualMovingCorrectionExteriorExpression p X e d R ζ i j))
      (fun x=>h x i j+materialNativeLie e d ξ x i j) O := by
  intro w ξ x hx
  let A := actualMovingCorrectionAxialExpression p X d R ζ
  let slots := actualMovingCorrectionSlots h m
  have E (k : Fin 4) : eval slots (A k) =ᶠ[𝓝 x] (fun y=>ξ y k) := by
    filter_upwards [show ∀ᶠ y in 𝓝 x,y∈O from hO.mem_nhds hx] with y hy
    exact original_actual_moving_correction_axial_expression_exact p X d R h m ζ hO hg hv k hy
  have D (k a : Fin 4) : scalarPartial (eval slots (A k)) (d a) x =
      fderiv ℝ (fun y=>ξ y k) x (d a) := by
    unfold scalarPartial
    rw [(E k).fderiv_eq]
  unfold actualMovingCorrectionExteriorExpression materialNativeLie
  simp only [eval, eval_finSum, show actualMovingCorrectionAxialExpression p X d R ζ=A from rfl,
    show actualMovingCorrectionSlots h m=slots from rfl,fun k=>(E k).eq_of_nhds,D]
  congr 1
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

#print axioms original_actual_moving_correction_axial_expression_order
#print axioms original_actual_moving_correction_x_expression_order
#print axioms original_actual_moving_correction_chart_expression_order
#print axioms original_actual_moving_correction_x_expression_exact
#print axioms original_actual_moving_correction_exterior_expression_order
#print axioms original_actual_moving_correction_axial_expression_exact
#print axioms original_actual_moving_correction_chart_expression_exact
#print axioms original_actual_moving_correction_exterior_expression_exact
end SAQG.Sections.Gravity.MaterialGramConnection
