import Gravity.MaterialActualTameMetricEstimate

/-! The source's two-cutoff exterior construction for the actual
metric differential. Neither the cutoff nor its complement is ever
inverted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem actual_tame_covariant_germ {U Ui : H→M3} {A B : H→Tangent} {q : H}
    (he : A=ᶠ[𝓝 q] B) (d : H) : covariant U Ui A d q=covariant U Ui B d q := by
  apply Prod.ext
  · funext i
    have g : (fun x=>(A x).1 i)=ᶠ[𝓝 q](fun x=>(B x).1 i) :=
      he.mono (fun x hx=>congrArg (fun W : Tangent=>W.1 i) hx)
    change fderiv ℝ (fun x=>(A x).1 i) q d=fderiv ℝ (fun x=>(B x).1 i) q d
    rw [g.fderiv_eq]
  · have g : (fun x=>(A x).2)=ᶠ[𝓝 q](fun x=>(B x).2) :=
      he.mono (fun x hx=>congrArg Prod.snd hx)
    unfold covariant
    rw [g.fderiv_eq,he.eq_of_nhds]

theorem original_actual_metric_differential_germ
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) {A B : H→Tangent} {q : H}
    (he : A=ᶠ[𝓝 q] B) (i j : H) :
    materialMetricVariation κ F U Ui A i j q=materialMetricVariation κ F U Ui B i j q := by
  unfold materialMetricVariation
  rw [actual_tame_covariant_germ he i,actual_tame_covariant_germ he j]

/-- The exterior field supplies the true complement of the cutoff.
The further cutoff on displacement is identically one near the first
cutoff's closed support, so it cannot introduce a metric derivative
error anywhere that the inner branch is read. -/
theorem original_actual_metric_exterior_blend_right_inverse
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (h : H→MaterialSmallMatrix) (χ η : H→ℝ) (O : Set H) :
    let C := fun x=>actualMaterialMissingArray κ F U Ui x d (N x)
    let Y := actualMaterialLocalMetricTest κ F U Ui d N C h
    let V := fun q=>η q • Y q
    (tsupport χ⊆O) → (∀ q∈tsupport χ,η=ᶠ[𝓝 q](fun _=>1)) →
    (∀ q∈O,∀ i j,materialMetricVariation κ F U Ui Y (d i) (d j) q=h q i j) →
    (∀ q i j,χ q*materialMetricVariation κ F U Ui V (d i) (d j) q+
      (1-χ q)*h q i j=h q i j) ∧
      tsupport V⊆tsupport η ∩ tsupport h := by
  intro C Y V hcut hfar hsol
  constructor
  · intro q i j
    by_cases z : χ q=0
    · simp [z]
    · have qP : q∈tsupport χ := subset_closure z
      have ev : V=ᶠ[𝓝 q]Y := (hfar q qP).mono (fun x hx=>by
        change η x • Y x=Y x
        rw [hx,one_smul])
      rw [original_actual_metric_differential_germ κ F U Ui ev (d i) (d j),
        hsol q (hcut qP) i j]
      ring
  · exact fun q hq=>⟨tsupport_smul_subset_left η Y hq,
      original_actual_material_local_metric_test_support κ F U Ui d N C h
        (tsupport_smul_subset_right η Y hq)⟩

#print axioms original_actual_metric_differential_germ
#print axioms original_actual_metric_exterior_blend_right_inverse
end SAQG.Sections.Gravity.MaterialGramConnection
