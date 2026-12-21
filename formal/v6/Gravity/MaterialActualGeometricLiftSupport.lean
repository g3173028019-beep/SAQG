import Gravity.MaterialActualGeometricNormalRepair

/-! Compact-support transport in the literal local geometric lift, not
just support of the intermediate scalar curl current. The field is
zero on the whole zero germ of the prescribed tensor and tangent. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
open Matrix Filter Set
open scoped Topology BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_material_tangent_variation_zero_germ
    (κ : ℝ) (F : H→Laboratory) (U Uinv : H→M3) (d : Fin 4→H)
    (ξ : H→Fin 4→ℝ) (q : H) (z : ξ=ᶠ[𝓝 q] 0) (i j : Fin 4) :
    materialTangentMetricVariation κ F U Uinv d ξ i j q=0 := by
  have P (a : Fin 4) :
      loweredMaterialDisplacement κ F U Uinv d ξ a=ᶠ[𝓝 q] (fun _=>0) := by
    filter_upwards [z] with x zx
    unfold loweredMaterialDisplacement
    change ξ x=0 at zx
    rw [zx]
    simp
  have X (a b : Fin 4) :
      scalarPartial (loweredMaterialDisplacement κ F U Uinv d ξ a) (d b) q=0 := by
    unfold scalarPartial
    rw [(P a).fderiv_eq]
    simp
  have Q : ξ q=0 := z.eq_of_nhds
  rw [materialTangentMetricVariation,X,X,Q]
  simp

theorem original_actual_material_geometric_lift_zero_germ
    (κ : ℝ) (F : H→Laboratory) (U Uinv : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (ξ : H→Fin 4→ℝ) (h : H→MaterialSmallMatrix) (q : H)
    (zh : h=ᶠ[𝓝 q] 0) (zξ : ξ=ᶠ[𝓝 q] 0) :
    actualMaterialGeometricDisplacement κ F U Uinv d N ξ h=ᶠ[𝓝 q] 0 := by
  have Z : ∀ᶠ x in 𝓝 q, ξ=ᶠ[𝓝 x] 0 := eventually_eventually_nhds.2 zξ
  filter_upwards [zh,Z] with x h0 x0
  change h x=0 at h0
  have ξ0 : ξ x=0 := x0.eq_of_nhds
  have r0 :
      (fun i=>h x (materialNineMetricPair i).1 (materialNineMetricPair i).2-
        materialTangentMetricVariation κ F U Uinv d ξ
          (materialNineMetricPair i).1 (materialNineMetricPair i).2 x)=(0:Fin 9→ℝ) := by
    funext i
    rw [h0,original_actual_material_tangent_variation_zero_germ κ F U Uinv d ξ x x0]
    simp
  have N0 : actualMaterialGeometricNormalCorrection κ F U Uinv d N ξ h x=0 := by
    unfold actualMaterialGeometricNormalCorrection
    rw [r0]
    simp [actualMaterialNormalTest]
  change actualMaterialGeometricDisplacement κ F U Uinv d N ξ h x=0
  rw [actualMaterialGeometricDisplacement,N0,ξ0]
  simp

theorem original_actual_material_geometric_lift_support
    (κ : ℝ) (F : H→Laboratory) (U Uinv : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (ξ : H→Fin 4→ℝ) (h : H→MaterialSmallMatrix) :
    tsupport (actualMaterialGeometricDisplacement κ F U Uinv d N ξ h)⊆tsupport ξ∪tsupport h := by
  intro q hq
  by_contra z
  have h0 : h=ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hx=>z (Or.inr hx))
  have ξ0 : ξ=ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hx=>z (Or.inl hx))
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    (original_actual_material_geometric_lift_zero_germ κ F U Uinv d N ξ h q h0 ξ0)) hq

#print axioms original_actual_material_tangent_variation_zero_germ
#print axioms original_actual_material_geometric_lift_zero_germ
#print axioms original_actual_material_geometric_lift_support
end SAQG.Sections.Gravity.MaterialGramConnection
