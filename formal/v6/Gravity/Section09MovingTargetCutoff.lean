import Gravity.Section09MovingCorrectionGerm

/-! Split the actual target increments before applying the physical
right inverse. The metric cutoff is pulled back with its tensor. The
mark cutoff uses the unretreated argument. Smooth zero-extensions
therefore require no differentiation of a post-solve output weight. -/
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Sections.Gravity.QuietAnalyticChart
variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def targetMetricShare (θ : H→ℝ) (h : H→MaterialSmallMatrix) : H→MaterialSmallMatrix :=
  fun q=>θ q • h q

def targetMarkShare (θ m : H→ℝ) : H→ℝ := fun q=>θ q*m q

theorem original_target_metric_share_inside_pullback (Φ : H→H) (d : Fin 4→H)
    (e : Fin 4→H→L[ℝ]ℝ) (θ : H→ℝ) (h : H→MaterialSmallMatrix) (q : H) :
    actualMaterialTensorPullback Φ d e (targetMetricShare θ h) q =
      θ (Φ q) • actualMaterialTensorPullback Φ d e h q := by
  ext i j
  simp only [actualMaterialTensorPullback,targetMetricShare,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  ring

def transportedTargetSupport (Φ : H→H) (θ : H→ℝ) : Set H :=
  Φ ⁻¹' tsupport θ ∪ tsupport θ

theorem original_transported_target_support_closed (Φ : H→H) (hΦ : Continuous Φ) (θ : H→ℝ) :
    IsClosed (transportedTargetSupport Φ θ) :=
  (isClosed_closure.preimage hΦ).union isClosed_closure

private theorem zero_germ_off_closed_target_support (θ : H→ℝ) {q : H} (hq : q∉tsupport θ) :
    θ=ᶠ[𝓝 q] 0 := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with x hx
  exact Function.notMem_support.mp fun H=>hx (subset_tsupport _ H)

theorem original_target_split_inputs_zero_germ
    (Φ : H→H) (hΦ : Continuous Φ) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    (θ : H→ℝ) (h : H→MaterialSmallMatrix) (m : H→ℝ) {q : H}
    (outside : q∉transportedTargetSupport Φ θ) :
    (actualMaterialTensorPullback Φ d e (targetMetricShare θ h)=ᶠ[𝓝 q] 0) ∧
      (targetMarkShare θ m=ᶠ[𝓝 q] 0) := by
  have l : Φ q∉tsupport θ := fun t=>outside (Or.inl t)
  have r : q∉tsupport θ := fun t=>outside (Or.inr t)
  have L : θ ∘ Φ=ᶠ[𝓝 q] (fun _=>0) :=
    (zero_germ_off_closed_target_support θ l).comp_tendsto (hΦ.tendsto q)
  refine ⟨?_,?_⟩
  · filter_upwards [L] with x hx
    rw [original_target_metric_share_inside_pullback Φ d e θ h x]
    change θ (Φ x)=0 at hx
    simp [hx]
  · filter_upwards [zero_germ_off_closed_target_support θ r] with x hx
    change θ x=0 at hx
    simp [targetMarkShare,hx]

def extendCorrectionByZero (O : Set H) [DecidablePred (·∈O)] (f : H→V) : H→V :=
  fun q=>if q∈O then f q else 0

theorem original_extension_by_zero_on_active_germ (O : Set H) [DecidablePred (·∈O)]
    (hO : IsOpen O) (f : H→V) {q : H} (hq : q∈O) :
    extendCorrectionByZero O f=ᶠ[𝓝 q] f := by
  filter_upwards [hO.mem_nhds hq] with x hx
  simp [extendCorrectionByZero,hx]

theorem original_source_cutoff_extension_smooth
    (K O : Set H) [DecidablePred (·∈O)] (hK : IsClosed K) (hO : IsOpen O) (inside : K⊆O)
    (f : H→V) (smooth : ∀ q∈O,ContDiffAt ℝ ∞ f q) (zero : ∀ q∈O, q∉K → f q=0) :
    ContDiff ℝ ∞ (extendCorrectionByZero O f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q∈O
  · exact (smooth q hq).congr_of_eventuallyEq (original_extension_by_zero_on_active_germ O hO f hq)
  · apply (contDiffAt_const (c:=(0:V))).congr_of_eventuallyEq
    have N : q∈Kᶜ := fun hk=>hq (inside hk)
    filter_upwards [hK.isOpen_compl.mem_nhds N] with x hx
    by_cases h : x∈O
    · simp [extendCorrectionByZero,h,zero x h hx]
    · simp [extendCorrectionByZero,h]

namespace Site
variable {L : Site H} {O : Set H}

theorem Valid.original_target_split_correction_smooth
    (a : L.Valid O) [DecidablePred (·∈O)] (Φ : H→H) (hΦ : Continuous Φ)
    (e : Fin 4→H→L[ℝ]ℝ) (θ : H→ℝ) (h : H→MaterialSmallMatrix) (m : H→ℝ)
    (inside : transportedTargetSupport Φ θ⊆O)
    (metric : ∀ q∈O, MaterialSmoothRows (actualMaterialTensorPullback Φ L.d e (targetMetricShare θ h)) q)
    (mark : ∀ q∈O, ContDiffAt ℝ ∞ (targetMarkShare θ m) q) :
    let u := actualMaterialTensorPullback Φ L.d e (targetMetricShare θ h)
    let v := targetMarkShare θ m
    ContDiff ℝ ∞ (extendCorrectionByZero O (L.correction u v)) ∧
      ContDiff ℝ ∞ (extendCorrectionByZero O (L.shift u v)) := by
  intro u v
  have Z (q : H) (hq : q∈O) (ho : q∉transportedTargetSupport Φ θ) :=
    a.zero_supported_correction hq (original_target_split_inputs_zero_germ Φ hΦ L.d e θ h m ho).1
      (original_target_split_inputs_zero_germ Φ hΦ L.d e θ h m ho).2
  refine ⟨?_,?_⟩
  · exact original_source_cutoff_extension_smooth _ _ (original_transported_target_support_closed Φ hΦ θ)
      a.1 inside _ (fun q hq=>a.smCorrection metric (mark q hq) hq)
      (fun q hq ho=>(Z q hq ho).1.eq_of_nhds)
  · exact original_source_cutoff_extension_smooth _ _ (original_transported_target_support_closed Φ hΦ θ)
      a.1 inside _ (fun q hq=>contDiffAt_pi.mpr (a.smShift metric (mark q hq) hq))
      (fun q hq ho=>(Z q hq ho).2.eq_of_nhds)

#print axioms original_target_metric_share_inside_pullback
#print axioms original_target_split_inputs_zero_germ
#print axioms Valid.original_target_split_correction_smooth
end Site
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9
