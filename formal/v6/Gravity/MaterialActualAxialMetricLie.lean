import Gravity.MaterialActualSmoothTangentSplit

/-! The genuine tangent material shift acts on the actual native
metric by its coordinate Lie derivative. This is the independent
metric half of the manuscript's axial mark compensation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Filter Set
open scoped Topology BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def actualMaterialTangentField (F : H→Laboratory) (U Ui : H→M3)
    (d : Fin 4→H) (ξ : H→Fin 4→ℝ) (q : H) : Tangent :=
  ∑ k,ξ q k • targetVelocity F U Ui (d k) q

def actualMaterialLieMetric (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3)
    (d : Fin 4→H) (ξ : H→Fin 4→ℝ) (i j : Fin 4) (q : H) : ℝ :=
  ∑ k, (ξ q k*scalarPartial (inducedGram κ F U Ui (d i) (d j)) (d k) q +
    scalarPartial (fun x=>ξ x k) (d i) q*inducedGram κ F U Ui (d k) (d j) q +
    scalarPartial (fun x=>ξ x k) (d j) q*inducedGram κ F U Ui (d k) (d i) q)

private theorem axialPartialProductSum
    (f g : Fin 4→H→ℝ) (d q : H)
    (hf : ∀ k,DifferentiableAt ℝ (f k) q) (hg : ∀ k,DifferentiableAt ℝ (g k) q) :
    scalarPartial (fun x=>∑ k,f k x*g k x) d q =
      ∑ k,(scalarPartial (f k) d q*g k q+f k q*scalarPartial (g k) d q) := by
  let ev : (H→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) d
  have HD := HasFDerivAt.fun_sum (u:=Finset.univ)
    (fun k _=>(hf k).hasFDerivAt.fun_mul (hg k).hasFDerivAt)
  change ev (fderiv ℝ (fun x=>∑ k,f k x*g k x) q)=_
  rw [HD.fderiv,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change f k q*scalarPartial (g k) d q+g k q*scalarPartial (f k) d q=_
  ring

theorem original_actual_material_axial_tangent_is_metric_lie
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (h : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (ξ : H→Fin 4→ℝ)
    (hξ : ∀ k,DifferentiableAt ℝ (fun x=>ξ x k) q) (i j : Fin 4) :
    materialTangentMetricVariation κ F U Ui d ξ i j q=
      actualMaterialLieMetric κ F U Ui d ξ i j q := by
  have P (a b : Fin 4) :
      scalarPartial (loweredMaterialDisplacement κ F U Ui d ξ a) (d b) q =
        ∑ k,(scalarPartial (fun x=>ξ x k) (d b) q*inducedGram κ F U Ui (d k) (d a) q+
          ξ q k*scalarPartial (inducedGram κ F U Ui (d k) (d a)) (d b) q) :=
    axialPartialProductSum (fun k x=>ξ x k) (fun k=>inducedGram κ F U Ui (d k) (d a))
      (d b) q hξ
      (fun k=>(targetPair_analytic κ (targetVelocity_analytic h.lab h.compact h.inverse (d k))
        (targetVelocity_analytic h.lab h.compact h.inverse (d a))).differentiableAt)
  rw [materialTangentMetricVariation,P,P]
  unfold actualMaterialLieMetric
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold materialFirstKind
  ring

theorem original_actual_material_tangent_field_induces_lie
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (h : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (ξ : H→Fin 4→ℝ)
    (hξ : ∀ k,DifferentiableAt ℝ (fun x=>ξ x k) q)
    (hY : DifferentiableMaterialTest (actualMaterialTangentField F U Ui d ξ) q)
    (i j : Fin 4) :
    materialMetricVariation κ F U Ui (actualMaterialTangentField F U Ui d ξ) (d i) (d j) q =
      actualMaterialLieMetric κ F U Ui d ξ i j q := by
  have D := original_actual_material_smooth_tangent_normal_split κ h d ξ
    (Y:=actualMaterialTangentField F U Ui d ξ) (N:=fun _=>0) hY
    (Filter.Eventually.of_forall (fun x=> (add_zero (actualMaterialTangentField F U Ui d ξ x)).symm))
    (Filter.Eventually.of_forall fun x k=>(targetLowering κ (targetVelocity F U Ui (d k) x)).map_zero) i j
  change materialMetricVariation κ F U Ui (actualMaterialTangentField F U Ui d ξ) (d i) (d j) q =
    materialTangentMetricVariation κ F U Ui d ξ i j q-
      2*targetPair κ 0 (secondForm F U Ui (d i) (d j) q) at D
  have z : targetPair κ 0 (secondForm F U Ui (d i) (d j) q)=0 :=
    (targetLowering κ (secondForm F U Ui (d i) (d j) q)).map_zero
  rw [z,mul_zero,sub_zero] at D
  exact D.trans (original_actual_material_axial_tangent_is_metric_lie κ h d ξ hξ i j)

#print axioms original_actual_material_axial_tangent_is_metric_lie
#print axioms original_actual_material_tangent_field_induces_lie
end SAQG.Sections.Gravity.MaterialGramConnection
