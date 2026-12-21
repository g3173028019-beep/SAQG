import Gravity.Section27CoreScale

/-! RECOVERY DRAFT. Retained direct physical overlap and four-core
deficit statements from the former specimen source, with no assertion
that the other original quantitative lemmas or exact file bytes survive. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

theorem actual_core_cone_overlap_metric (W : Profile) (c ρ : ℝ)
    (hc : c<1) (hr : W.b≤ρ) (i j : Fin 2) :
    let σ := ρ+c*coreMoment W.w W.b/(1-c)
    radialMetric (coreRadius W.w c) ρ i j=radialMetric (fun z=>(1-c)*z) σ i j := by
  intro σ
  have h := (core_missing_angle_and_equal_radius W c ρ hc hr).2.1
  change coreRadius W.w c ρ=(1-c)*σ at h
  simp [radialMetric,h]

theorem reasonably_separated_cores_disjoint {X : Type} [PseudoMetricSpace X]
    (x y : X) (a b : ℝ) (sep : a+b≤dist x y) :
    Disjoint (Metric.ball x a) (Metric.ball y b) := by
  rw [Set.disjoint_left]
  intro z hx hy
  have h := dist_triangle x z y
  rw [dist_comm x z] at h
  have h₁ : dist z x<a := hx
  have h₂ : dist z y<b := hy
  linarith

theorem actual_four_resolved_unit_core_total (W : Fin 4→Profile) :
    (∑ i, ∫ ρ in (0:ℝ)..(W i).b, (∫ φ in (0:ℝ)..(2*Real.pi),
      radialGaussian (coreRadius (W i).w (1/2)) ρ*coreRadius (W i).w (1/2) ρ)) =
    4*Real.pi := by
  simp_rw [actual_core_radial_deficit _ (1/2) (by norm_num) (by norm_num)]
  norm_num <;> ring

#print axioms actual_core_cone_overlap_metric
#print axioms reasonably_separated_cores_disjoint
#print axioms actual_four_resolved_unit_core_total
end SAQG.Full.Gravity.ProductScreen
