import Gravity.MaterialActualAxialPullbackComp

/-! The actual material chart has four native spacetime directions and
thirteen material offsets. An axial coordinate change acts only on
the former. The tangent plane condition in the general pullback
identity is automatic for this genuine class, not a new field law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter
open scoped Topology BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart

def originalMaterialSpacetimeDirections : Fin 4→MovingInput :=
  ![((1,0,0,0),0),((0,1,0,0),0),((0,0,1,0),0),((0,0,0,1),0)]

def originalMaterialSpacetimeDual : Fin 4→MovingInput→L[ℝ]ℝ :=
  let a := ContinuousLinearMap.fst ℝ Spacetime FieldOffsets
  let b := (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ×ℝ)).comp a
  let c := (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).comp b
  ![(ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ×ℝ)).comp a,
    (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).comp b,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp c,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp c]

theorem original_material_spacetime_frame_dual (a i : Fin 4) :
    originalMaterialSpacetimeDual a (originalMaterialSpacetimeDirections i)=if a=i then 1 else 0 := by
  fin_cases a <;> fin_cases i <;> rfl

private theorem original_material_spacetime_frame_expand (x : Spacetime) :
    ((x,0) : MovingInput)=∑ i,originalMaterialSpacetimeDual i (x,0) • originalMaterialSpacetimeDirections i := by
  rcases x with ⟨a,b,c,d⟩
  rw [Fin.sum_univ_four]
  change ((a,b,c,d),0)=
    a • (((1,0,0,0),0) : MovingInput)+b • ((0,1,0,0),0)+
      c • ((0,0,1,0),0)+d • ((0,0,0,1),0)
  simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]

def actualAxialSpacetimeExtension (ψ : Spacetime→Spacetime) (q : MovingInput) : MovingInput :=
  (ψ q.1,q.2)

theorem original_actual_spacetime_extension_derivative (ψ : Spacetime→Spacetime)
    (q : MovingInput) (hψ : DifferentiableAt ℝ ψ q.1) (u : MovingInput) :
    fderiv ℝ (actualAxialSpacetimeExtension ψ) q u=(fderiv ℝ ψ q.1 u.1,u.2) :=
  congrArg (fun L : MovingInput→L[ℝ]MovingInput=>L u)
    ((hψ.hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd).fderiv

theorem original_actual_spacetime_extension_respects_chart (ψ : Spacetime→Spacetime)
    (q : MovingInput) (hψ : DifferentiableAt ℝ ψ q.1) :
    RespectsMaterialCoordinatePlane (actualAxialSpacetimeExtension ψ)
      originalMaterialSpacetimeDirections originalMaterialSpacetimeDual q := by
  intro i
  have off : (originalMaterialSpacetimeDirections i).2=0 := by fin_cases i <;> rfl
  unfold actualMaterialCoordinateJacobian
  simp only [original_actual_spacetime_extension_derivative ψ q hψ,off]
  exact original_material_spacetime_frame_expand (fderiv ℝ ψ q.1 (originalMaterialSpacetimeDirections i).1)

theorem original_actual_spacetime_extension_inverse_germ (ψ Φ : Spacetime→Spacetime)
    (q : MovingInput) (h : Φ ∘ ψ=ᶠ[𝓝 q.1]id) :
    actualAxialSpacetimeExtension Φ ∘ actualAxialSpacetimeExtension ψ=ᶠ[𝓝 q]id :=
  (continuous_fst.continuousAt.tendsto.eventually h).mono (fun _ hx=>
    Prod.ext hx rfl)

#print axioms original_material_spacetime_frame_dual
#print axioms original_actual_spacetime_extension_derivative
#print axioms original_actual_spacetime_extension_respects_chart
#print axioms original_actual_spacetime_extension_inverse_germ
end SAQG.Sections.Gravity.MaterialGramConnection
