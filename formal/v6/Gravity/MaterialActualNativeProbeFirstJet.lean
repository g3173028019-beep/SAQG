import Gravity.MaterialActualNativeProbeScalar

/-! Source §9: actual retained scalar probe in the same three-channel
physical differential as the true registered metric and mark. This is
the untransformed material output differential at ψ=1. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Filter Matrix
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def nativeProbeHistoryAxial (p : ChartParameters) (d : Fin 4→MovingInput)
    (dy : MovingInput) (it iz : Fin 4) (N : MovingInput→Fin 9→Tangent)
    (h : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ) :
    MovingInput→Fin 4→ℝ :=
  actualNativeCoordinateAxial p d dy it iz (fun x=>
    m x-nativeMaterialMarkResponse p dy (nativeComputedMetricOffset p d N h) x)

def nativeProbeHistoryMaterialLift (p : ChartParameters) (d : Fin 4→MovingInput)
    (dy : MovingInput) (it iz : Fin 4) (N : MovingInput→Fin 9→Tangent)
    (h : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ) (q : MovingInput) : MovingInput :=
  nativeComputedMetricOffset p d N h q + materialAxialVelocity d (nativeProbeHistoryAxial p d dy it iz N h m) q

/-- Literal three-channel readout, with retained probe in the middle,
matching the source map (X,Ψ) ↦ (g,Ψ,ℳ). -/
def actualNativeProbeHistoryOutput (p : ChartParameters) (d : Fin 4→MovingInput)
    (dy : MovingInput) (W : MovingInput→MovingInput) (ξ : MovingInput→Fin 4→ℝ)
    (Ψ σ : MovingInput→E) (q : MovingInput) (i j : Fin 4) (t : ℝ) : ℝ×E×ℝ :=
  (nativeMaterialVariationMetric p d W (t,q) i j,
    nativeScalarProbeCurve Ψ σ d ξ t q,
    nativeMaterialVariationMark p dy W (t,q))

theorem original_native_history_metric_mark_scalar_probe_first_jet
    (p : ChartParameters) (d : Fin 4→MovingInput) (dy : MovingInput) (it iz : Fin 4)
    (axes : it≠iz) (N : MovingInput→Fin 9→Tangent) (h : MovingInput→MaterialSmallMatrix)
    (Ψ σ : MovingInput→E) (m : MovingInput→ℝ) {O : Set MovingInput} (hO : IsOpen O)
    (data : ∀ q∈O,OriginalNativeAxialCollarData p d N q)
    (hs : ∀ q∈O,MaterialSmoothRows h q) (sym : ∀ q∈O,∀ i j,h q i j=h q j i)
    (ms : ∀ q∈O,ContDiffAt ℝ ∞ m q)
    (mj : ∀ q∈O,ContDiffAt ℝ ∞ (movingActualMark p) (q,dy))
    (rank : ∀ q∈O,actualTameNativeAxialDet p (fun y=>(y,dy)) dy (fun _=>d it) (fun _=>d iz) q≠0)
    (q : MovingInput) (hq : q∈O) (i j : Fin 4) :
    let ξ := nativeProbeHistoryAxial p d dy it iz N h m
    let W := nativeProbeHistoryMaterialLift p d dy it iz N h m
    HasDerivAt (actualNativeProbeHistoryOutput p d dy W ξ Ψ σ q i j)
      (h q i j+actualMaterialLieMetric p.κ (movingLaboratory p) (movingU p) (movingInv p) d ξ i j q,
        σ q+nativeScalarProbeLie Ψ d ξ q,m q) 0 := by
  intro ξ W
  let V := nativeComputedMetricOffset p d N h
  have Vd := original_actual_computed_native_offset_regular_on p d N h hO data hs
  have allS (x : MovingInput) (hx : x∈O) :
      (∀ i,ContDiffAt ℝ ∞ (fun y=>ξ y i) x) ∧ ContDiffAt ℝ ∞ (materialAxialVelocity d ξ) x ∧
        ContDiffAt ℝ ∞ W x :=
    original_actual_native_axial_quantities_smooth p d dy it iz V m x (Vd x hx) (ms x hx) (mj x hx) (rank x hx)
  have nb : ∀ᶠ x in 𝓝 q,x∈O := hO.mem_nhds hq
  have hW : ∀ᶠ x in 𝓝 q,ContDiffAt ℝ ∞ W x ∧
      MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) x :=
    nb.mono (fun x hx=>⟨(allS x hx).2.2,
      ⟨fun i=>((data x hx).physical.lab i).contDiffAt.of_le le_top,
        (data x hx).physical.compact.contDiffAt.of_le le_top,
        (data x hx).physical.inverse.contDiffAt.of_le le_top⟩⟩)
  have D := original_actual_native_variation_metric_derivative p d hW i j
  have M := original_actual_computed_native_axial_metric_response p d N h q (data q hq)
    (hs q hq) (sym q hq) ξ (fun j=>((allS q hq).1 j).differentiableAt (by simp))
    (original_actual_material_axial_tangent_differentiable p d ξ q (data q hq).physical (allS q hq).1) i j
  have M' : HasDerivAt (fun t=>nativeMaterialVariationMetric p d W (t,q) i j)
      (h q i j+actualMaterialLieMetric p.κ (movingLaboratory p) (movingU p) (movingInv p) d ξ i j q) 0 :=
    M ▸ D
  have P := (original_actual_native_mark_covectors_smooth p dy q (mj q hq)).1.differentiableAt (by simp)
  have mR : nativeMaterialMarkResponse p dy W q=m q :=
    original_actual_native_joint_mark_residual p d dy it iz axes V m q P (nb.mono (fun x hx=>rank x hx))
      ((Vd q hq).differentiableAt (by simp)) ((allS q hq).2.1.differentiableAt (by simp))
  have T := original_actual_native_variation_mark_derivative p dy
    ((allS q hq).2.2.differentiableAt (by simp)) ((mj q hq).differentiableAt (by simp))
  exact M'.prodMk ((original_native_retained_probe_derivative Ψ σ d ξ q).prodMk (mR ▸ T))

#print axioms original_native_history_metric_mark_scalar_probe_first_jet
end SAQG.Sections.Gravity.MaterialGramConnection
