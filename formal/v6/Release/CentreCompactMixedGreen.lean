import Release.CentreRetardedMultiplier
import Release.CentreCompactGreen

/-! The scalar-vector spectral presentations also determine all mixed
incoming/record amplitudes. Real scalar Green fibres may therefore be
projected at the amplitude level rather than by multiplying probabilities. -/
namespace SAQG.Release.CentreRetardedMultiplier
open MeasureTheory Set ContinuousLinearMap
open SAQG.Release.CentreFibreMeasure SAQG.Release.ScalarRetardedOscillator
open scoped InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1700000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def polarization (d : H→ℝ) (u v : H) : ℂ :=
  ((d (u+v)-d (u-v))/4 : ℝ) +
    ((d (u-Complex.I • v)-d (u+Complex.I • v))/4 : ℝ) * Complex.I

theorem polarization_selfadjoint (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (u v : H) :
    polarization (fun x => (inner ℂ x (T x)).re) u v = inner ℂ u (T v) := by
  have hsym : inner ℂ v (T u) = star (inner ℂ u (T v)) := by
    have he : T.adjoint=T := hT.star_eq
    calc
      _ = inner ℂ (T.adjoint v) u := (T.adjoint_inner_left u v).symm
      _ = inner ℂ (T v) u := by rw [he]
      _ = _ := (inner_conj_symm (T v) u).symm
  have hre : (inner ℂ (T v) u).re = (inner ℂ u (T v)).re := by
    rw [← inner_conj_symm (T v) u]
    rfl
  have him : (inner ℂ (T v) u).im = -(inner ℂ u (T v)).im := by
    rw [← inner_conj_symm (T v) u]
    rfl
  unfold polarization
  apply Complex.ext <;>
    simp [map_add,map_sub,map_smul,inner_add_left,inner_sub_left,inner_add_right,
      inner_sub_right,inner_smul_left,inner_smul_right,hsym,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im] <;>
    first | (rw [hre]; ring) | (rw [him]; ring)

variable {X : Type*}

def compactMixedGreen (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (g : ℝ→X→ℝ)
    (u v : H) (x : X) : ℂ := polarization (fun a => geometricVectorGreen R hR g a x) u v

theorem centreRetarded_compactMixed
    (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (p t : ℝ) (u v : H) :
    inner ℂ u (centreRetarded R p t v) =
      compactMixedGreen R hR (retarded p) u v t := by
  have hT : IsSelfAdjoint (centreRetarded R p t) := cfc_predicate _ R
  rw [← polarization_selfadjoint _ hT u v]
  unfold compactMixedGreen
  congr 1
  exact funext (fun x => centreRetarded_spectral R hR p t x)

theorem compactMixedGreen_support [TopologicalSpace X] (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hs : spectrum ℝ R ⊆ Icc 0 1)
    (g : ℝ→X→ℝ) (J : Set X) (hJ : IsClosed J)
    (hg : ∀ m ≥ 0, ∀ x ∉ J, g m x=0) (u v : H) :
    tsupport (compactMixedGreen R hR g u v) ⊆ J := by
  apply closure_minimal _ hJ
  intro x hx
  by_contra hJx
  have ez (a : H) : geometricVectorGreen R hR g a x=0 := by
    by_contra H
    exact hJx (geometricVectorGreen_closed_future R hR hs g J hJ hg a (subset_closure H))
  exact hx (by simp [compactMixedGreen,polarization,ez])

#print axioms polarization_selfadjoint
#print axioms centreRetarded_compactMixed
#print axioms compactMixedGreen_support
end
end SAQG.Release.CentreRetardedMultiplier
