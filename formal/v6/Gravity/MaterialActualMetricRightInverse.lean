import Gravity.MaterialActualGeometricLift
import Gravity.MaterialActualMetricTangentReadback
import Gravity.MaterialActualScalarLift

/-! Local §9 eleven-equation construction, metric stage. The raised
Christoffel symbols and cofactor ξ are computed from the literal induced
metric. The proof does not assert the moving ring satisfies the margins,
does not join angular seams, and does not solve the mark stage. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix Filter Set
open scoped BigOperators Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Full metric response of the actual local linear material lift,
on a smooth regular germ with supplied source geometric margins.
The remaining registration/axial coordinate compensation is separate. -/
theorem original_actual_material_local_all_ten_metric_tests
    (κ : ℝ) {F : H→Laboratory} {U Uinv : H→M3} {q : H}
    (hField : AnalyticFieldAt F U Uinv q) (d : Fin 4→H) (N : H→Fin 9→Tangent)
    (C h : H→MaterialSmallMatrix)
    (hg : ∀ᶠ x in 𝓝 q,(actualMaterialGramArray κ F U Uinv d x).det≠0)
    (normal : ∀ᶠ x in 𝓝 q,∀ a i,targetPair κ (N x a) (targetVelocity F U Uinv (d i) x)=0)
    (rank : ∀ᶠ x in 𝓝 q,(actualMaterialNineNormalMatrix κ F U Uinv x d (N x)).det≠0)
    (hC : ∀ i j,DifferentiableAt ℝ (fun x=>C x i j) q)
    (cs : ∀ i j,C q i j=C q j i) (hn : ∀ᶠ x in 𝓝 q,(C x).det≠0)
    (tt : C q 0 0=1) (hs : ∀ i j,h q i j=h q j i)
    (kernel : ∃ v : Fin 4→ℝ,
      (∑ i,∑ j,C q i j • secondForm F U Uinv (d i) (d j) q) =
       ∑ i,v i • targetVelocity F U Uinv (d i) q) :
    let Γ := actualMaterialRaisedSymbols κ F U Uinv d
    let f := actualMaterialPrescribedHalfTrace C h
    let X := actualMaterialScalarLift d C Γ f
    let ξ := actualMaterialRaisedTangent κ F U Uinv d X
    let V := actualMaterialGeometricDisplacement κ F U Uinv d N ξ h
    (∀ i,ContDiffAt ℝ ∞ (fun x=>actualMaterialDensityOmega d C Γ x i) q) →
    ContDiffAt ℝ ∞ f q →
    (materialCurlSquare (d 0) (fun i=>d i.succ)
      (fun x=>actualMaterialDensityOmega d C Γ x 0)
      (fun i x=>actualMaterialDensityOmega d C Γ x i.succ) q≠0) →
    (∀ i,DifferentiableAt ℝ (fun x=>X x i) q) →
    DifferentiableMaterialTest V q →
    ∀ i j,materialMetricVariation κ F U Uinv V (d i) (d j) q=h q i j := by
  intro Γ f X ξ V hΩ hf hc hX hV
  have R := original_actual_material_scalar_lift d C Γ f q hC hX hΩ cs hn hf hc
  apply original_actual_material_geometric_reconstruction κ hField d N ξ (C q) h hV normal rank tt hs kernel
  have H (i j : Fin 4) : materialTangentMetricVariation κ F U Uinv d ξ i j q =
      actualMaterialXiCovariant d Γ X q i j + actualMaterialXiCovariant d Γ X q j i :=
    original_actual_material_tangent_variation_from_raised_symbols κ F U Uinv d X hg i j
  have flip : (∑ i,∑ j,C q i j * actualMaterialXiCovariant d Γ X q j i)=
      (∑ i,∑ j,C q i j * actualMaterialXiCovariant d Γ X q i j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [cs j i]
  let D := fun i j : Fin 4=>actualMaterialXiCovariant d Γ X q i j
  have P (i j : Fin 4) :
      C q i j*materialTangentMetricVariation κ F U Uinv d ξ i j q =
        C q i j*D i j+C q i j*D j i :=
    (congrArg (fun r : ℝ=>C q i j*r) (H i j)).trans (mul_add _ _ _)
  calc
    _ = (∑ i,∑ j,C q i j*D i j)+(∑ i,∑ j,C q i j*D j i) := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _=>P i j)
    _ = f q+f q := congrArg₂ (fun a b : ℝ=>a+b) R (flip.trans R)
    _ = _ := by
      let S := ∑ i,∑ j,C q i j*h q i j
      change S/2+S/2=S
      exact add_halves _

#print axioms original_actual_material_local_all_ten_metric_tests
end SAQG.Sections.Gravity.MaterialGramConnection
