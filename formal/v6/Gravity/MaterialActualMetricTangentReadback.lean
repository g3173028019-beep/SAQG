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

def actualMaterialGramArray (κ : ℝ) (F : H→Laboratory) (U Uinv : H→M3)
    (d : Fin 4→H) (q : H) : MaterialSmallMatrix :=
  Matrix.of (fun i j=>inducedGram κ F U Uinv (d i) (d j) q)

def actualMaterialRaisedSymbols (κ : ℝ) (F : H→Laboratory) (U Uinv : H→M3)
    (d : Fin 4→H) : MaterialSymbols H :=
  fun q k i j=>
    ∑ l, (actualMaterialGramArray κ F U Uinv d q)⁻¹ l k *
      materialFirstKind κ F U Uinv (d l) (d i) (d j) q

def actualMaterialRaisedTangent (κ : ℝ) (F : H→Laboratory) (U Uinv : H→M3)
    (d : Fin 4→H) (X : H→Fin 4→ℝ) (q : H) : Fin 4→ℝ :=
  actualMaterialLoweredXi (actualMaterialGramArray κ F U Uinv d) X q

theorem original_actual_material_tangent_variation_from_raised_symbols
    (κ : ℝ) (F : H→Laboratory) (U Uinv : H→M3) (d : Fin 4→H)
    (X : H→Fin 4→ℝ) {q : H}
    (hg : ∀ᶠ x in 𝓝 q,(actualMaterialGramArray κ F U Uinv d x).det≠0)
    (i j : Fin 4) :
    materialTangentMetricVariation κ F U Uinv d (actualMaterialRaisedTangent κ F U Uinv d X) i j q =
      actualMaterialXiCovariant d (actualMaterialRaisedSymbols κ F U Uinv d) X q i j +
        actualMaterialXiCovariant d (actualMaterialRaisedSymbols κ F U Uinv d) X q j i := by
  let g := actualMaterialGramArray κ F U Uinv d
  let ξ := actualMaterialRaisedTangent κ F U Uinv d X
  let Γ := actualMaterialRaisedSymbols κ F U Uinv d
  have low (a : Fin 4) :
      loweredMaterialDisplacement κ F U Uinv d ξ a =ᶠ[𝓝 q] (fun x=>X x a) := by
    filter_upwards [hg] with x hx
    have gsymm (k : Fin 4) : g x k a=g x a k :=
      targetPair_symm κ _ _
    change (∑ k,ξ x k*g x k a)=X x a
    calc
      (∑ k,ξ x k*g x k a)=(g x *ᵥ ξ x) a := by
        unfold mulVec dotProduct
        apply Finset.sum_congr rfl
        intro k _
        rw [gsymm k,mul_comm]
      _=X x a := congrFun (original_actual_material_C_raises_the_current g X x hx) a
  have P (a b : Fin 4) :
      scalarPartial (loweredMaterialDisplacement κ F U Uinv d ξ a) (d b) q =
        scalarPartial (fun x=>X x a) (d b) q := by
    unfold scalarPartial
    rw [(low a).fderiv_eq]
  have G (a b : Fin 4) :
      (∑ l,ξ q l*materialFirstKind κ F U Uinv (d l) (d a) (d b) q) =
        ∑ k, Γ q k a b * X q k := by
    change (∑ l,(∑ k,(g q)⁻¹ l k * X q k) * materialFirstKind κ F U Uinv (d l) (d a) (d b) q)=_
    change _=∑ k,(∑ l,(g q)⁻¹ l k *
      materialFirstKind κ F U Uinv (d l) (d a) (d b) q)*X q k
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have Γsym (k : Fin 4) : Γ q k i j=Γ q k j i := by
    unfold Γ actualMaterialRaisedSymbols
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    unfold materialFirstKind
    rw [show inducedGram κ F U Uinv (d i) (d j)=inducedGram κ F U Uinv (d j) (d i) from
      funext fun x=>targetPair_symm κ _ _]
    ring
  change materialTangentMetricVariation κ F U Uinv d ξ i j q =
    actualMaterialXiCovariant d Γ X q i j + actualMaterialXiCovariant d Γ X q j i
  rw [materialTangentMetricVariation,P,P,G,actualMaterialXiCovariant,actualMaterialXiCovariant]
  simp_rw [←Γsym]
  ring

def actualMaterialPrescribedHalfTrace (C h : H→MaterialSmallMatrix) (q : H) : ℝ :=
  (∑ i,∑ j,C q i j*h q i j)/2

#print axioms original_actual_material_tangent_variation_from_raised_symbols
end SAQG.Sections.Gravity.MaterialGramConnection
