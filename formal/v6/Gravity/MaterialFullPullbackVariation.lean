import Gravity.MaterialCKPrincipalLinear

/-! Original §9 ll.2333–2344, using the same analytic laboratory and
compact fields, their actual connection, and the actual induced Gram
derivatives. No normal variation formula or first-kind symbol identity
is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def materialMetricVariation (κ : ℝ) (F : H→Laboratory) (U C : H→M3)
    (Y : H→Tangent) (i j : H) (q : H) : ℝ :=
  targetPair κ (covariant U C Y i q) (targetVelocity F U C j q)+
  targetPair κ (targetVelocity F U C i q) (covariant U C Y j q)

theorem actual_material_metric_response_from_covariant_leibniz
    (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {q : H}
    (h : AnalyticFieldAt F U C q) {Y : H→Tangent} (hY : AnalyticTangent Y q) (i j : H) :
    materialMetricVariation κ F U C Y i j q =
      scalarPartial (fun x=>targetPair κ (Y x) (targetVelocity F U C j x)) i q+
      scalarPartial (fun x=>targetPair κ (Y x) (targetVelocity F U C i x)) j q-
      2*targetPair κ (Y q) (secondForm F U C i j q) := by
  rw [target_pair_partial κ (U:=U) (C:=C) hY (targetVelocity_analytic h.lab h.compact h.inverse j) i,
    target_pair_partial κ (U:=U) (C:=C) hY (targetVelocity_analytic h.lab h.compact h.inverse i) j,
    materialMetricVariation,targetPair_symm κ (targetVelocity F U C i q)]
  change _=_+_-2*targetPair κ (Y q) (covariant U C (targetVelocity F U C j) i q)
  have sym : covariant U C (targetVelocity F U C i) j q =
      covariant U C (targetVelocity F U C j) i q :=
    raised_connection_torsion_free h.lab h.compact h.inverse h.inverseOn j i
  rw [sym]
  ring

/-- The lower-index Christoffel coefficient computed from the actual
induced metric, not from an independent background. -/
def materialFirstKind (κ : ℝ) (F : H→Laboratory) (U C : H→M3)
    (k i j : H) (q : H) : ℝ :=
  (scalarPartial (inducedGram κ F U C k j) i q+
    scalarPartial (inducedGram κ F U C k i) j q-
    scalarPartial (inducedGram κ F U C i j) k q)/2

theorem actual_material_first_kind_is_tangential_second_form
    (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {q : H}
    (h : AnalyticFieldAt F U C q) (k i j : H) :
    targetPair κ (targetVelocity F U C k q) (secondForm F U C i j q)=
      materialFirstKind κ F U C k i j q := by
  unfold materialFirstKind
  linarith only [initial_spatial_Gram_rows κ h k i j]

def loweredMaterialDisplacement (κ : ℝ) (F : H→Laboratory) (U C : H→M3)
    (dir : Fin 4→H) (ξ : H→Fin 4→ℝ) (i : Fin 4) (q : H) : ℝ :=
  ∑ k,ξ q k*inducedGram κ F U C (dir k) (dir i) q

/-- The precise symmetric covariant derivative of a material tangential
field, in lowered-symbol form. It requires no independent connection. -/
def materialTangentMetricVariation (κ : ℝ) (F : H→Laboratory) (U C : H→M3)
    (dir : Fin 4→H) (ξ : H→Fin 4→ℝ) (i j : Fin 4) (q : H) : ℝ :=
  scalarPartial (loweredMaterialDisplacement κ F U C dir ξ j) (dir i) q+
  scalarPartial (loweredMaterialDisplacement κ F U C dir ξ i) (dir j) q-
  2*(∑ k,ξ q k*materialFirstKind κ F U C (dir k) (dir i) (dir j) q)

theorem original_actual_material_full_tangent_normal_split
    (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {q : H}
    (h : AnalyticFieldAt F U C q) (dir : Fin 4→H) (ξ : H→Fin 4→ℝ)
    {Y N : H→Tangent} (hY : AnalyticTangent Y q)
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
  rw [actual_material_metric_response_from_covariant_leibniz κ h hY, hk, hk, B,
    materialTangentMetricVariation]
  ring

/-- This really is the derivative of the physical pullback for a
native prepared field depending on the variation direction s. -/
theorem original_native_gram_direction_is_material_variation
    (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {q : H}
    (h : AnalyticFieldAt F U C q) (i j s : H) :
    scalarPartial (inducedGram κ F U C i j) s q =
      materialMetricVariation κ F U C (targetVelocity F U C s) i j q := by
  rw [inducedGram_partial κ h,materialMetricVariation]
  change targetPair κ (secondForm F U C s i q) (targetVelocity F U C j q)+
    targetPair κ (targetVelocity F U C i q) (secondForm F U C s j q)=
    targetPair κ (secondForm F U C i s q) (targetVelocity F U C j q)+
    targetPair κ (targetVelocity F U C i q) (secondForm F U C j s q)
  rw [raised_connection_torsion_free h.lab h.compact h.inverse h.inverseOn s i,
    raised_connection_torsion_free h.lab h.compact h.inverse h.inverseOn s j]

/-- First variations do not acquire support off the closed support of
the displacement. This is an actual germ statement, usable on every
overlapping material chart without claiming a global analytic test. -/
theorem original_material_metric_variation_support_germ
    (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {q : H}
    (h : AnalyticFieldAt F U C q) {Y : H→Tangent} (hY : AnalyticTangent Y q)
    (zero : Y =ᶠ[𝓝 q] 0) (i j : H) :
    materialMetricVariation κ F U C Y i j q=0 := by
  rw [actual_material_metric_response_from_covariant_leibniz κ h hY]
  have Z (u : H) :
      (fun x=>targetPair κ (Y x) (targetVelocity F U C u x)) =ᶠ[𝓝 q] (fun _=>0) := by
    filter_upwards [zero] with x hx
    change Y x=0 at hx
    rw [hx]
    exact map_zero (targetLowering κ (targetVelocity F U C u x))
  unfold scalarPartial
  rw [(Z j).fderiv_eq,(Z i).fderiv_eq,zero.eq_of_nhds]
  have e : targetPair κ 0 (secondForm F U C i j q)=0 :=
    map_zero (targetLowering κ (secondForm F U C i j q))
  simp [e]

#print axioms actual_material_metric_response_from_covariant_leibniz
#print axioms actual_material_first_kind_is_tangential_second_form
#print axioms original_actual_material_full_tangent_normal_split
#print axioms original_native_gram_direction_is_material_variation
#print axioms original_material_metric_variation_support_germ
end SAQG.Sections.Gravity.MaterialGramConnection
