import Gravity.MaterialActualNativeProbeBoundarySupport
import Gravity.MaterialFixedBoundarySolutionLift

/-! Adapter from the actual native pointwise probe/metric/mark
first jet to the previously checked fixed-boundary Jacobi theorem.
Faithful history readouts, history differentiability and admissible
global test/gauge domains are separate prerequisites. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter Matrix
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.FixedBoundaryJacobi

variable {X Y E G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup G] [Module ℝ G]

private theorem native_registered_probe_history_readout_derivative
    (F : X→Y) (x : X) (v : X) (curve : ℝ→X) (init : curve 0=x)
    (f : DifferentiableAt ℝ F x) (c : HasDerivAt curve v 0) (read : Y→L[ℝ] (ℝ×E×ℝ)) :
    HasDerivAt (fun t=>read (F (curve t))) (read (fderiv ℝ F x v)) 0 :=
  read.hasFDerivAt.comp_hasDerivAt 0 (f.hasFDerivAt.comp_hasDerivAt_of_eq 0 c init.symm)

/-- This packages an actual modeled history first jet if the history
realization has faithful component readouts; the pointwise
differential is derived from the original material and probe curves,
not assumed as a field in the history realization. -/
theorem original_actual_scalar_probe_fixed_boundary_first_jet
    (F : X→Y) (x : X) (V : Submodule ℝ X) (W : Submodule ℝ Y)
    (lift : W→ₗ[ℝ]V) (gauge : G→ₗ[ℝ]W) (axial : W→ₗ[ℝ]G)
    (p : ChartParameters) (d : Fin 4→MovingInput) (dy : MovingInput) (it iz : Fin 4)
    (axes : it≠iz) (N : MovingInput→Fin 9→Tangent) (Ψ : MovingInput→E)
    (O : Set MovingInput) (hO : IsOpen O)
    (h : W→MovingInput→MaterialSmallMatrix) (σ : W→MovingInput→E) (m : W→MovingInput→ℝ)
    (data : ∀ q∈O,OriginalNativeAxialCollarData p d N q)
    (hs : ∀ y q,q∈O → MaterialSmoothRows (h y) q) (sym : ∀ y q,q∈O → ∀ i j,h y q i j=h y q j i)
    (ms : ∀ y q,q∈O → ContDiffAt ℝ ∞ (m y) q)
    (mj : ∀ q∈O,ContDiffAt ℝ ∞ (movingActualMark p) (q,dy))
    (rank : ∀ q∈O,actualTameNativeAxialDet p (fun y=>(y,dy)) dy (fun _=>d it) (fun _=>d iz) q≠0)
    (read : O→Fin 4→Fin 4→Y→L[ℝ] (ℝ×E×ℝ))
    (separate : ∀ u v : W,(∀ q i j,read q i j u=read q i j v)→u=v)
    (c : W→ℝ→X) (init : ∀ y,c y 0=x)
    (cJet : ∀ y,HasDerivAt (c y) (lift y : X) 0)
    (f : DifferentiableAt ℝ F x)
    (admissible : ∀ v : V,fderiv ℝ F x v∈W) :
    let ξ := fun y=>nativeProbeHistoryAxial p d dy it iz N (h y) (m y)
    let V₀ := fun y=>nativeProbeHistoryMaterialLift p d dy it iz N (h y) (m y)
    (∀ (y : W) q i j,(fun t=>read q i j (F (c y t)))=ᶠ[𝓝 (0:ℝ)]
      actualNativeProbeHistoryOutput p d dy (V₀ y) (ξ y) Ψ (σ y) q i j) →
    (∀ (y : W) q i j,read q i j (y:Y)=(h y q i j,σ y q,m y q)) →
    (∀ (y : W) q i j,read q i j (gauge (axial y) : Y)=
      (actualMaterialLieMetric p.κ (movingLaboratory p) (movingU p) (movingInv p) d (ξ y) i j q,
        nativeScalarProbeLie Ψ d (ξ y) q,0)) →
    ∃ J : NativeFixedBoundaryFirstJet F x V W G,
      J.nativeLift=lift ∧ J.axialTangent=gauge ∧ J.axialCorrection=axial := by
  intro ξ V₀ model target gaugeModel
  let D : V→ₗ[ℝ]W := (fderiv ℝ F x).toLinearMap.restrict (p:=V) (q:=W) (fun {v} hv=>admissible ⟨v,hv⟩)
  have property (y : W) : D (lift y)=y+gauge (axial y) := by
    apply separate
    intro q i j
    have G₀ := native_registered_probe_history_readout_derivative
      F x (lift y : X) (c y) (init y) f (cJet y) (read q i j)
    have H := original_native_history_metric_mark_scalar_probe_first_jet p d dy it iz axes N
      (h y) Ψ (σ y) (m y) hO data (hs y) (sym y) (ms y) mj rank q q.property i j
    have R := G₀.unique (H.congr_of_eventuallyEq (model y q i j))
    change read q i j (fderiv ℝ F x (lift y : X))=_
    rw [Submodule.coe_add,map_add,target,gaugeModel]
    simpa only [Prod.mk_add_mk,add_zero] using R
  exact ⟨⟨D,fun _=>rfl,lift,gauge,axial,property⟩,rfl,rfl,rfl⟩

/-- Consume Geometry's fixed-boundary Jacobi quotient theorem on the
same admissible history domains. The remaining nullness hypothesis is
the actual common action's gauge nullness, not inferred from mere
boundary support or pointwise covariance. -/
theorem original_registered_scalar_probe_Jacobi_quotient
    {F : X→Y} {x : X} {V : Submodule ℝ X} {W : Submodule ℝ Y}
    (J : NativeFixedBoundaryFirstJet F x V W G)
    (F2 : ContDiff ℝ 2 F) (I : Y→ℝ) (I2 : ContDiff ℝ 2 I)
    (stationary : fderiv ℝ I (F x)=0)
    (Gauge : ∀ ξ,actualBoundaryJacobi I (F x) W (J.axialTangent ξ)=0) :
    Function.Surjective ((LinearMap.range (fixedBoundarySolutionGauge J I Gauge)).mkQ.comp
      (fixedBoundaryMaterialSolutionMap J F2 I I2 stationary Gauge)) :=
  original_fixed_boundary_physical_solution_map_onto J F2 I I2 stationary Gauge

#print axioms original_actual_scalar_probe_fixed_boundary_first_jet
#print axioms original_registered_scalar_probe_Jacobi_quotient
end SAQG.Sections.Gravity.MaterialGramConnection
