import Gravity.ReggeInterpolation

/-! Tangential matching of the actual lowest-order Regge interpolant:
two coincident tetrahedron facets have the same physical line-integral
edge moments. Polarization gives equality of the reconstructed restriction
on every pair of tangential vectors, even for cells with different scales. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar
open scoped BigOperators
noncomputable section

private def interpRight (S : AffineCell) (g : Coord → EdgeMetric Coord) (u : Coord) :
    Coord →ₗ[ℝ] ℝ where
  toFun v := interpolant S g u v
  map_add' v w := by
    simp [interpolant,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a v := by
    simp [interpolant,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,mul_left_comm]

def interpBilinear (S : AffineCell) (g : Coord → EdgeMetric Coord) :
    Coord →ₗ[ℝ] Coord →ₗ[ℝ] ℝ where
  toFun u := interpRight S g u
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change interpolant S g (u+v) w=interpolant S g u w+interpolant S g v w
    simp [interpolant,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' a u := by
    apply LinearMap.ext
    intro w
    change interpolant S g (a • u) w=a*interpolant S g u w
    simp [interpolant,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,mul_left_comm]

theorem interpBilinear_symm (S : AffineCell) (g : Coord → EdgeMetric Coord) (u v : Coord) :
    interpBilinear S g u v=interpBilinear S g v u := by
  change interpolant S g u v=interpolant S g v u
  unfold interpolant
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [coefficients_symm S g j i]
  ring

theorem interpolant_physical_edge (S : AffineCell) (g : Coord → EdgeMetric Coord) (i j : Vtx) :
    interpBilinear S g (S.vertex j-S.vertex i) (S.vertex j-S.vertex i)=physicalMoment S g i j := by
  rw [physicalMoment_normalize,S.side_vector,map_smul]
  rw [map_smul]
  change S.h*(S.h*interpolant S g (S.dir i j) (S.dir i j)) = _
  rw [interpolant_direction_moment]
  ring

/-- The physical moments are exactly the true first variation of the
fixed-endpoint geodesic squared lengths, for the previously checked
flat perturbation family and the actual two affine endpoints. -/
theorem physicalMoment_first_variation (S : AffineCell) (i j : Vtx) (A : FlatEdgeFamily Coord)
    (hStart : A.s=S.vertex i) (hDir : A.e=S.vertex j-S.vertex i) :
    HasDerivAt A.energy (physicalMoment S A.k i j) 0 := by
  have h := A.variation
  rw [hStart,hDir] at h
  exact h

abbrev FacetLabel := Option (Fin 3)

def tangentialVector (z : FacetLabel → Coord) (u : Fin 3 → ℝ) : Coord :=
  ∑ i : Fin 3, u i • (z (some i)-z none)

theorem shared_facet_tangential_match (S T : AffineCell) (g : Coord → EdgeMetric Coord)
    (f h : FacetLabel → Vtx) (hMatch : ∀ i, S.vertex (f i)=T.vertex (h i))
    (u v : Fin 3 → ℝ) :
    interpBilinear S g (tangentialVector (S.vertex ∘ f) u) (tangentialVector (S.vertex ∘ f) v)=
    interpBilinear T g (tangentialVector (S.vertex ∘ f) u) (tangentialVector (S.vertex ∘ f) v) := by
  let A := interpBilinear S g
  let B := interpBilinear T g
  let z := S.vertex ∘ f
  let d := fun i : Fin 3 => z (some i)-z none
  have hE (i j : FacetLabel) : A (z j-z i) (z j-z i)=B (z j-z i) (z j-z i) := by
    have e (k : FacetLabel) : z k = T.vertex (h k) := hMatch k
    have hMom : physicalMoment S g (f i) (f j)=physicalMoment T g (h i) (h j) := by
      simp only [physicalMoment,AffineCell.along,hMatch]
    calc
      _ = physicalMoment S g (f i) (f j) := interpolant_physical_edge S g (f i) (f j)
      _ = physicalMoment T g (h i) (h j) := hMom
      _ = _ := by rw [e i,e j]; exact (interpolant_physical_edge T g (h i) (h j)).symm
  have hp (i j : Fin 3) : A (d i) (d j)=B (d i) (d j) := by
    have hd : d j-d i=z (some j)-z (some i) := by unfold d; abel
    have h₁ := hE none (some i)
    have h₂ := hE none (some j)
    have h₃ := hE (some i) (some j)
    change A (d i) (d i)=B (d i) (d i) at h₁
    change A (d j) (d j)=B (d j) (d j) at h₂
    rw [←hd] at h₃
    simp only [map_sub,LinearMap.sub_apply] at h₃
    have hSA : A (d j) (d i)=A (d i) (d j) := interpBilinear_symm S g _ _
    have hSB : B (d j) (d i)=B (d i) (d j) := interpBilinear_symm T g _ _
    linarith
  change A (∑ i, u i • d i) (∑ j, v j • d j) = B (∑ i, u i • d i) (∑ j, v j • d j)
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  simp only [hp]

end
end SAQG.Sections.Gravity.ReggeInterpolation
