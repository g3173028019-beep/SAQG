import Gravity.MaterialActualSmoothTest

/-! Literal geometric reconstruction of a §9 material linear test using the
exact real normal matrix, not a postulated whole-metric linear inverse. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Set Filter
open scoped BigOperators Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_material_smooth_tangent_normal_split
    (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {q : H}
    (h : AnalyticFieldAt F U C q) (dir : Fin 4→H) (ξ : H→Fin 4→ℝ)
    {Y N : H→Tangent} (hY : DifferentiableMaterialTest Y q)
    (split : ∀ᶠ x in 𝓝 q, Y x=(∑ k,ξ x k • targetVelocity F U C (dir k) x)+N x)
    (normal : ∀ᶠ x in 𝓝 q,∀ k,targetPair κ (N x) (targetVelocity F U C (dir k) x)=0)
    (i j : Fin 4) :
    materialMetricVariation κ F U C Y (dir i) (dir j) q =
      materialTangentMetricVariation κ F U C dir ξ i j q-
        2*targetPair κ (N q) (secondForm F U C (dir i) (dir j) q) := by
  have lower (a : Fin 4) :
      (fun x=>targetPair κ (Y x) (targetVelocity F U C (dir a) x)) =ᶠ[𝓝 q]
      loweredMaterialDisplacement κ F U C dir ξ a := by
    filter_upwards [split,normal] with x s n
    let L := targetLowering κ (targetVelocity F U C (dir a) x)
    change L (Y x)=_
    rw [s,map_add,map_sum]
    have zn : L (N x)=0 := n a
    rw [zn,add_zero]
    simp only [map_smul,smul_eq_mul,loweredMaterialDisplacement,inducedGram]
    rfl
  have hk (a b : Fin 4) :
      scalarPartial (fun x=>targetPair κ (Y x) (targetVelocity F U C (dir a) x)) (dir b) q=
        scalarPartial (loweredMaterialDisplacement κ F U C dir ξ a) (dir b) q := by
    unfold scalarPartial
    rw [(lower a).fderiv_eq]
  have B :
      targetPair κ (Y q) (secondForm F U C (dir i) (dir j) q)=
        (∑ k,ξ q k*materialFirstKind κ F U C (dir k) (dir i) (dir j) q)+
        targetPair κ (N q) (secondForm F U C (dir i) (dir j) q) := by
    let L := targetLowering κ (secondForm F U C (dir i) (dir j) q)
    change L (Y q)=_
    have S := (show Y =ᶠ[𝓝 q] (fun x=>(∑ k,ξ x k • targetVelocity F U C (dir k) x)+N x) from split).eq_of_nhds
    rw [S,map_add,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul]
    change ξ q k*targetPair κ (targetVelocity F U C (dir k) q)
      (secondForm F U C (dir i) (dir j) q)=_
    rw [actual_material_first_kind_is_tangential_second_form κ h]
  rw [original_actual_material_smooth_test_response κ h hY, hk, hk, B,
    materialTangentMetricVariation]
  ring

#print axioms original_actual_material_smooth_tangent_normal_split
end SAQG.Sections.Gravity.MaterialGramConnection
