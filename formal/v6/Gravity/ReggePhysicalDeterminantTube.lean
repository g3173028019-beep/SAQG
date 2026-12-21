import Gravity.ReggeUniformPhysicalWedge
import Gravity.ReggeWedgeDeterminantMargins

/-! The actual recovered Lorentz Gram of a physical ten-edge simplex
lies on one common strict analytic branch throughout its real length
Taylor segment, under primitive hinge/facet/cell determinant bounds
at the base geometry and a propagated length discrepancy. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 800000

theorem actual_wedge_contDiffOn_normalized_Gram (P : PhysicalNormalPlane)
    (S : AffineCell) (a : ℝ) (ha : a≠0) (u v : NVec ℝ) (pos : Bool) (n : ℕ∞ω) :
    ContDiffOn ℝ n (fun l : PhysicalWedgeEdgeData => P.actualEdgeWedge S (a^2 • l) pos u v)
      (normalizedPhysicalGram S a (normalizedWedgeFrame P a u v) ⁻¹' wedgeStrict) := by
  rw [actual_wedge_eq_universal P S a ha u v pos]
  exact (wedgeUniversal_contDiffOn pos n).comp_continuousLinearMap _

/-- The parameters C, μ, U and A concern the physical normalized base
Gram matrix and its explicit recovery map. There is no hypothesis on
the angle's gradient/Hessian or on a curvature remainder. -/
theorem actual_wedge_variation_tube_of_physical_Gram_determinants
    (C μ U A : ℝ) (hμ : 0<μ) (hA : 0≤A) :
    ∃ δ : ℝ, 0<δ ∧ ∀ j : ℕ, ∃ B : ℝ, 0≤B ∧
      ∀ (P : PhysicalNormalPlane) (S : AffineCell) (a : ℝ) (u v : NVec ℝ)
        (l₀ d : PhysicalWedgeEdgeData) (pos : Bool),
      let L := normalizedPhysicalGram S a (normalizedWedgeFrame P a u v)
      let M := L l₀
      a≠0 →
      (∀ i k,‖a*S.directionCoeffs (normalizedWedgeFrame P a u v i) k‖≤A) →
      (∀ i k,M i k=M k i) →
      ‖M‖≤C →
      μ≤wedgeTangentDet M →
      wedgeTangentDet M≤U →
      μ*U≤(wedgeFacetMatrix M 2).det →
      μ*U≤(wedgeFacetMatrix M 3).det →
      μ*U≤-(Matrix.of M).det →
      24*A^2*‖d‖≤δ →
      ∀ t∈Icc (0:ℝ) 1,
        L (l₀+t • d)∈wedgeStrict ∧
        ‖iteratedFDeriv ℝ j
          (fun l : PhysicalWedgeEdgeData => P.actualEdgeWedge S (a^2 • l) pos u v) (l₀+t • d)‖≤B := by
  obtain ⟨δ₀,hδ₀,hS₀,_⟩ := compactWedgeClass_uniform_ambient C μ hμ false
  obtain ⟨δ₁,hδ₁,hB⟩ := physical_normalized_wedges_uniform C μ A hμ
  let δ := min δ₀ δ₁
  refine ⟨δ,lt_min hδ₀ hδ₁,?_⟩
  intro j
  obtain ⟨B,hB₀,hB₁⟩ := hB j
  refine ⟨B,hB₀,?_⟩
  intro P S a u v l₀ d pos L M ha hcoef hSym hNorm hdet hmax hF hF' hFull hsmall t ht
  have hk := compactWedgeClass_of_geometric_Gram_determinants M C μ U hμ hSym hNorm hdet hmax hF hF' hFull
  have hL : ‖L‖≤24*A^2 := normalizedPhysicalGram_norm S a A _ hA hcoef
  have hτ := physical_normalized_length_segment_in_GramTube L l₀ d C μ δ (24*A^2)
    (by positivity) hL hk hsmall t ht
  exact ⟨hS₀ ((cthickening_mono (min_le_left _ _) _) hτ),
    hB₁ P S a u v _ pos ha hcoef hA ((cthickening_mono (min_le_right _ _) _) hτ)⟩

#print axioms actual_wedge_contDiffOn_normalized_Gram
#print axioms actual_wedge_variation_tube_of_physical_Gram_determinants
end
end SAQG.Sections.Gravity.ReggeInterpolation
