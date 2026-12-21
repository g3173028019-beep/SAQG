import Gravity.MaterialActualNativeProbeFirstJet

/-! Boundary support of the same native test. Germ equality to the
unperturbed fields actually fixes all local boundary readouts when
the permitted fixed-boundary conditions depend on those germs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter Matrix
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem original_actual_computed_native_offset_support (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (h : MovingInput→MaterialSmallMatrix) :
    tsupport (nativeComputedMetricOffset p d N h)⊆tsupport h := by
  apply closure_minimal _ (isClosed_tsupport h)
  intro q hq
  by_contra z
  have z0 := image_eq_zero_of_notMem_tsupport (fun b=>z
    (original_actual_material_local_metric_test_support p.κ (movingLaboratory p) (movingU p)
      (movingInv p) d N (nativeComputedMissing p d N) h b))
  change nativeComputedMetricOffset p d N h q≠0 at hq
  apply hq
  unfold nativeComputedMetricOffset actualDecodedMaterialMetricTest
  rw [z0]
  have zR : tangentReadings (0:Tangent)=0 := tangentReadingLinear.map_zero
  simp [decodedOffsetLift,zR,offsetDirection]

theorem original_actual_native_mark_response_support (p : ChartParameters) (dy : MovingInput)
    (V : MovingInput→MovingInput) :
    tsupport (nativeMaterialMarkResponse p dy V)⊆tsupport V := by
  apply closure_minimal _ (isClosed_tsupport V)
  intro q hq
  by_contra z
  have g : V=ᶠ[𝓝 q] (fun _=>0) := notMem_tsupport_iff_eventuallyEq.mp z
  exact hq (by simp [nativeMaterialMarkResponse,g.eq_of_nhds,g.fderiv_eq])

theorem original_native_probe_history_lift_support
    (p : ChartParameters) (d : Fin 4→MovingInput) (dy : MovingInput) (it iz : Fin 4)
    (N : MovingInput→Fin 9→Tangent) (h : MovingInput→MaterialSmallMatrix)
    (Ψ σ : MovingInput→E) (m : MovingInput→ℝ) :
    let ξ := nativeProbeHistoryAxial p d dy it iz N h m
    let W := nativeProbeHistoryMaterialLift p d dy it iz N h m
    tsupport ξ⊆tsupport h∪tsupport m ∧
      tsupport W⊆tsupport h∪tsupport m ∧
      tsupport (nativeScalarProbeIncrement Ψ σ d ξ)⊆tsupport σ∪(tsupport h∪tsupport m) := by
  intro ξ W
  let V := nativeComputedMetricOffset p d N h
  have Z (q : MovingInput) (hq : q∉tsupport h∪tsupport m) : V q=0 ∧ ξ q=0 := by
    have zV : q∉tsupport V := fun a=>hq (Or.inl (original_actual_computed_native_offset_support p d N h a))
    have zM : q∉tsupport (nativeMaterialMarkResponse p dy V) :=
      fun a=>zV (original_actual_native_mark_response_support p dy V a)
    have A := image_eq_zero_of_notMem_tsupport zV
    have B := image_eq_zero_of_notMem_tsupport zM
    have C : m q=0 := image_eq_zero_of_notMem_tsupport (fun z=>hq (Or.inr z))
    refine ⟨A,?_⟩
    funext i
    change actualNativeCoordinateAxial p d dy it iz
      (fun x=>m x-nativeMaterialMarkResponse p dy V x) q i=0
    simp [actualNativeCoordinateAxial,B,C]
  have closed := (isClosed_tsupport h).union (isClosed_tsupport m)
  have X : tsupport ξ⊆tsupport h∪tsupport m := by
    apply closure_minimal _ closed
    intro q hq
    by_contra z
    exact hq (Z q z).2
  have M : tsupport W⊆tsupport h∪tsupport m := by
    apply closure_minimal _ closed
    intro q hq
    by_contra z
    have A := Z q z
    exact hq (by
      change V q+materialAxialVelocity d ξ q=0
      simp [materialAxialVelocity,A.1,A.2])
  exact ⟨X,M,(original_native_scalar_probe_increment_support Ψ σ d ξ).trans (union_subset_union_right _ X)⟩

/-- Compact support separated from the fixed boundary fixes the actual
material and probe germs, and fixes the corresponding coordinate map
as a germ, for every parameter. It does not claim any additional
overlap or global history condition from boundary support alone. -/
theorem original_native_probe_history_preserves_fixed_boundary_germs
    (p : ChartParameters) (d : Fin 4→MovingInput) (dy : MovingInput) (it iz : Fin 4)
    (N : MovingInput→Fin 9→Tangent) (h : MovingInput→MaterialSmallMatrix)
    (Ψ σ : MovingInput→E) (m : MovingInput→ℝ) (B U : Set MovingInput)
    (disj : Disjoint B U) (allowed : tsupport σ∪(tsupport h∪tsupport m)⊆U) :
    let ξ := nativeProbeHistoryAxial p d dy it iz N h m
    let W := nativeProbeHistoryMaterialLift p d dy it iz N h m
    ∀ q∈B,∀ t : ℝ,
      (fun x=>nativeMaterialVariationMap W (t,x))=ᶠ[𝓝 q]id ∧
      (nativeScalarProbeCurve Ψ σ d ξ t)=ᶠ[𝓝 q]Ψ ∧
      (materialAxialRetreat d ξ t)=ᶠ[𝓝 q]id := by
  intro ξ W q hq t
  obtain ⟨X,M,P⟩ := original_native_probe_history_lift_support p d dy it iz N h Ψ σ m
  have nb : q∉tsupport σ∪(tsupport h∪tsupport m) :=
    fun z=>Set.disjoint_left.mp disj hq (allowed z)
  have gn : W=ᶠ[𝓝 q](fun _=>0) :=
    notMem_tsupport_iff_eventuallyEq.mp (fun z=>nb (Or.inr (M z)))
  have gp : nativeScalarProbeIncrement Ψ σ d ξ=ᶠ[𝓝 q](fun _=>0) :=
    notMem_tsupport_iff_eventuallyEq.mp (fun z=>nb (P z))
  have gx : ξ=ᶠ[𝓝 q](fun _=>0) :=
    notMem_tsupport_iff_eventuallyEq.mp (fun z=>nb (Or.inr (X z)))
  refine ⟨gn.mono (fun x hx=>?_ ),gp.mono (fun x hx=>?_ ),gx.mono (fun x hx=>?_ )⟩
  · change x+t • W x=x
    rw [hx,smul_zero,add_zero]
  · change Ψ x+t • nativeScalarProbeIncrement Ψ σ d ξ x=Ψ x
    rw [hx,smul_zero,add_zero]
  · change x-t • materialAxialVelocity d ξ x=x
    simp [materialAxialVelocity,hx]

#print axioms original_actual_computed_native_offset_support
#print axioms original_actual_native_mark_response_support
#print axioms original_native_probe_history_lift_support
#print axioms original_native_probe_history_preserves_fixed_boundary_germs
end SAQG.Sections.Gravity.MaterialGramConnection
