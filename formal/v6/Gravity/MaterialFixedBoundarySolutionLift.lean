import Gravity.MaterialOnShellJacobiPullback
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Original §9→§11. The chain-rule Hessian is now evaluated on the
actual fixed-boundary admissible subspaces. A native decoded first
variation relative to the true axial gauge yields a genuine on-shell
solution lift modulo that gauge. No Pfaffian, Gaussian, or measure
argument is repeated, and no welded nonlinear history is asserted. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1750000
open Filter
open scoped Topology
namespace SAQG.Sections.Gravity.FixedBoundaryJacobi
noncomputable section

variable {X Y G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup G] [Module ℝ G]

/-- BoundaryX and BoundaryY are the specified physical test domains,
not arbitrary extensions of germs. Native lifting and its permitted
axial corrections must land in them, hence preserve the common
registered linear boundary/overlap conditions. -/
structure NativeFixedBoundaryFirstJet (F : X→Y) (x : X)
    (BoundaryX : Submodule ℝ X) (BoundaryY : Submodule ℝ Y) (G : Type*)
    [AddCommGroup G] [Module ℝ G] where
  outputTangent : BoundaryX→ₗ[ℝ]BoundaryY
  output_is_native : ∀ v : BoundaryX, (outputTangent v : Y)=fderiv ℝ F x v
  nativeLift : BoundaryY→ₗ[ℝ]BoundaryX
  axialTangent : G→ₗ[ℝ]BoundaryY
  axialCorrection : BoundaryY→ₗ[ℝ]G
  native_decoded_metric_mark_probe : ∀ y, outputTangent (nativeLift y)=
    y+axialTangent (axialCorrection y)

/-- Jacobi equation tested against exactly the same fixed-boundary
directions. Pairings with arbitrary impermissible end variations
play no role in this kernel. -/
def actualBoundaryJacobi (I : X→ℝ) (x : X) (Boundary : Submodule ℝ X) :
    Boundary →ₗ[ℝ] Boundary →ₗ[ℝ] ℝ :=
  (actionJacobi I x).domRestrict₁₂ Boundary Boundary

@[simp] theorem actualBoundaryJacobi_apply (I : X→ℝ) (x : X)
    (Boundary : Submodule ℝ X) (v w : Boundary) :
    actualBoundaryJacobi I x Boundary v w=actionJacobi I x v w := rfl

variable {F : X→Y} {x : X} {V : Submodule ℝ X} {W : Submodule ℝ Y}

theorem original_fixed_boundary_Jacobi_exact_pullback
    (D : NativeFixedBoundaryFirstJet F x V W G)
    (F2 : ContDiff ℝ 2 F) (I : Y→ℝ) (I2 : ContDiff ℝ 2 I)
    (On : fderiv ℝ I (F x)=0) (v w : V) :
    actualBoundaryJacobi (I ∘ F) x V v w =
      actualBoundaryJacobi I (F x) W (D.outputTangent v) (D.outputTangent w) := by
  simp only [actualBoundaryJacobi_apply,D.output_is_native]
  exact original_actual_on_shell_Frechet_Jacobi_pullback F I F2 I2 x On v w

theorem original_fixed_boundary_gauge_Jacobi_null_of_action_symmetry
    (D : NativeFixedBoundaryFirstJet F x V W G)
    (I : Y→ℝ) (I2 : ContDiff ℝ 2 I) (On : fderiv ℝ I (F x)=0)
    (φ : G→ℝ→Y→Y)
    (base : ∀ ξ, φ ξ 0 (F x)=F x)
    (direction : ∀ ξ, HasDerivAt (fun t=>φ ξ t (F x)) (D.axialTangent ξ : Y) 0)
    (invariant : ∀ ξ, ∀ᶠ t in 𝓝 (0:ℝ),
      I ∘ φ ξ t=I ∧ DifferentiableAt ℝ (φ ξ t) (F x) ∧
        Function.Surjective (fderiv ℝ (φ ξ t) (F x))) :
    ∀ ξ, actualBoundaryJacobi I (F x) W (D.axialTangent ξ)=0 := by
  intro ξ
  have G0 := original_actual_Jacobi_annihilates_invariant_gauge_orbit I I2 (φ ξ)
    (F x) (D.axialTangent ξ : Y) (base ξ) On (direction ξ) (invariant ξ)
  ext v
  exact congrArg (fun L : Y→ₗ[ℝ]ℝ=>L (v : Y)) G0

theorem original_material_solves_iff_measured_fixed_boundary
    (D : NativeFixedBoundaryFirstJet F x V W G)
    (F2 : ContDiff ℝ 2 F) (I : Y→ℝ) (I2 : ContDiff ℝ 2 I)
    (On : fderiv ℝ I (F x)=0)
    (Gauge : ∀ ξ, actualBoundaryJacobi I (F x) W (D.axialTangent ξ)=0)
    (v : V) :
    v ∈ LinearMap.ker (actualBoundaryJacobi (I ∘ F) x V) ↔
      D.outputTangent v ∈ LinearMap.ker (actualBoundaryJacobi I (F x) W) := by
  let H := actualBoundaryJacobi I (F x) W
  have symm (y z : W) : H y z=H z y :=
    original_actual_on_shell_Jacobi_symmetric I I2 (F x) y z
  have gauge₂ (y : W) (ξ : G) : H y (D.axialTangent ξ)=0 := by
    rw [symm]
    exact congrArg (fun A : W→ₗ[ℝ]ℝ=>A y) (Gauge ξ)
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    ext y
    have A := congrArg (fun L : V→ₗ[ℝ]ℝ=>L (D.nativeLift y)) hx
    change actualBoundaryJacobi (I ∘ F) x V v (D.nativeLift y)=0 at A
    rw [original_fixed_boundary_Jacobi_exact_pullback D F2 I I2 On,
      D.native_decoded_metric_mark_probe] at A
    change H (D.outputTangent v) (y+D.axialTangent (D.axialCorrection y))=0 at A
    rw [map_add,gauge₂,add_zero] at A
    exact A
  · intro hy
    ext w
    change actualBoundaryJacobi (I ∘ F) x V v w=0
    rw [original_fixed_boundary_Jacobi_exact_pullback D F2 I I2 On,hy,LinearMap.zero_apply]

/-- This defines the actual solver spaces and their induced map,
rather than postulating a solution-space isomorphism. -/
def fixedBoundaryMaterialSolutionMap
    (D : NativeFixedBoundaryFirstJet F x V W G)
    (F2 : ContDiff ℝ 2 F) (I : Y→ℝ) (I2 : ContDiff ℝ 2 I)
    (On : fderiv ℝ I (F x)=0)
    (Gauge : ∀ ξ, actualBoundaryJacobi I (F x) W (D.axialTangent ξ)=0) :
    (LinearMap.ker (actualBoundaryJacobi (I ∘ F) x V)) →ₗ[ℝ]
      (LinearMap.ker (actualBoundaryJacobi I (F x) W)) :=
  D.outputTangent.restrict (fun v hv=>
    (original_material_solves_iff_measured_fixed_boundary D F2 I I2 On Gauge v).mp hv)

def fixedBoundarySolutionGauge
    (D : NativeFixedBoundaryFirstJet F x V W G) (I : Y→ℝ)
    (Gauge : ∀ ξ, actualBoundaryJacobi I (F x) W (D.axialTangent ξ)=0) :
    G→ₗ[ℝ]LinearMap.ker (actualBoundaryJacobi I (F x) W) :=
  D.axialTangent.codRestrict _ (fun ξ=>LinearMap.mem_ker.mpr (Gauge ξ))

theorem original_fixed_boundary_physical_solution_map_onto
    (D : NativeFixedBoundaryFirstJet F x V W G)
    (F2 : ContDiff ℝ 2 F) (I : Y→ℝ) (I2 : ContDiff ℝ 2 I)
    (On : fderiv ℝ I (F x)=0)
    (Gauge : ∀ ξ, actualBoundaryJacobi I (F x) W (D.axialTangent ξ)=0) :
    Function.Surjective
      ((LinearMap.range (fixedBoundarySolutionGauge D I Gauge)).mkQ.comp
        (fixedBoundaryMaterialSolutionMap D F2 I I2 On Gauge)) := by
  let H := actualBoundaryJacobi I (F x) W
  let K := LinearMap.range (fixedBoundarySolutionGauge D I Gauge)
  intro q
  obtain ⟨y,rfl⟩ := K.mkQ_surjective q
  let v : V := D.nativeLift y
  have E : D.outputTangent v=(y:W)+D.axialTangent (D.axialCorrection y) :=
    D.native_decoded_metric_mark_probe y
  have S : D.outputTangent v∈LinearMap.ker H := by
    rw [E]
    exact (LinearMap.ker H).add_mem y.property (LinearMap.mem_ker.mpr (Gauge _))
  let vJ : LinearMap.ker (actualBoundaryJacobi (I ∘ F) x V) :=
    ⟨v,(original_material_solves_iff_measured_fixed_boundary D F2 I I2 On Gauge v).mpr S⟩
  have P : fixedBoundaryMaterialSolutionMap D F2 I I2 On Gauge vJ =
      y+fixedBoundarySolutionGauge D I Gauge (D.axialCorrection y) := Subtype.ext E
  refine ⟨vJ,?_⟩
  change K.mkQ (fixedBoundaryMaterialSolutionMap D F2 I I2 On Gauge vJ)=K.mkQ y
  have Z : K.mkQ (fixedBoundarySolutionGauge D I Gauge (D.axialCorrection y))=0 :=
    by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self _ _
  rw [P,map_add,Z,add_zero]

/-- Restriction to any selected finite measured solution subspace.
The final right inverse, including the type of admissible preimages,
is the one consumed by the existing §11 finite solution measure. No
assumption is made that a cut-off off-shell test is a Jacobi solution. -/
theorem original_selected_fixed_boundary_solution_lifts
    (D : NativeFixedBoundaryFirstJet F x V W G)
    (F2 : ContDiff ℝ 2 F) (I : Y→ℝ) (I2 : ContDiff ℝ 2 I)
    (On : fderiv ℝ I (F x)=0)
    (Gauge : ∀ ξ, actualBoundaryJacobi I (F x) W (D.axialTangent ξ)=0)
    (Modes : Submodule ℝ ((LinearMap.ker (actualBoundaryJacobi I (F x) W)) ⧸
      LinearMap.range (fixedBoundarySolutionGauge D I Gauge))) :
    let B := (LinearMap.range (fixedBoundarySolutionGauge D I Gauge)).mkQ.comp
      (fixedBoundaryMaterialSolutionMap D F2 I I2 On Gauge)
    let liftMode := B.restrict (p:=Modes.comap B) (q:=Modes)
      (fun {_} h=>h)
    ∃ L : Modes→Modes.comap B, Function.RightInverse L liftMode := by
  dsimp only
  let B := (LinearMap.range (fixedBoundarySolutionGauge D I Gauge)).mkQ.comp
    (fixedBoundaryMaterialSolutionMap D F2 I I2 On Gauge)
  have onto := original_fixed_boundary_physical_solution_map_onto D F2 I I2 On Gauge
  let Lift := B.restrict (p:=Modes.comap B) (q:=Modes) (fun {_} h=>h)
  have surj : Function.Surjective Lift := by
    intro m
    obtain ⟨v,hv⟩ := onto (m : _)
    have hm : v∈Modes.comap B := by
      change B v∈Modes
      rw [show B v=(m : _) from hv]
      exact m.property
    exact ⟨⟨v,hm⟩,Subtype.ext hv⟩
  exact ⟨Function.surjInv surj,Function.rightInverse_surjInv surj⟩

#print axioms original_fixed_boundary_Jacobi_exact_pullback
#print axioms original_fixed_boundary_gauge_Jacobi_null_of_action_symmetry
#print axioms original_material_solves_iff_measured_fixed_boundary
#print axioms original_fixed_boundary_physical_solution_map_onto
#print axioms original_selected_fixed_boundary_solution_lifts
end
end SAQG.Sections.Gravity.FixedBoundaryJacobi
