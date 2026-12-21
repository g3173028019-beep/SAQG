import Gravity.AffineCellBoundary
import Mathlib.Analysis.Convex.Measure

/-! The finite physical mesh volume pairing is the sum of the exact
oriented per-cell fluxes. Common boundary points are genuinely null for
Lebesgue measure, and disjoint cell interiors suffice for the decomposition. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff Function
noncomputable section

theorem AffineCell.physicalFrontier_null (S : AffineCell) :
    volume (frontier S.physicalSimplex)=0 := by
  rw [S.physicalSimplex_eq_registeredHull]
  exact (convex_convexHull ℝ _).addHaar_frontier volume

theorem affineCells_AEDisjoint (S T : AffineCell)
    (hint : Disjoint (interior S.physicalSimplex) (interior T.physicalSimplex)) :
    AEDisjoint volume S.physicalSimplex T.physicalSimplex := by
  unfold AEDisjoint
  apply measure_mono_null (t:=frontier S.physicalSimplex ∪ frontier T.physicalSimplex)
  · rintro x ⟨hxS,hxT⟩
    by_cases hS : x∈interior S.physicalSimplex
    · exact Or.inr ⟨subset_closure hxT,fun hT => Set.disjoint_left.mp hint hS hT⟩
    · exact Or.inl ⟨subset_closure hxS,hS⟩
  · exact measure_union_null S.physicalFrontier_null T.physicalFrontier_null

def weakFlatScalarOn (D : Set Coord) (η : Fin 4 → Fin 4 → ℝ)
    (k : ComponentField) (φ : Coord → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
    weight η a b i j * ∫ x in D, k x i j*derivativeIn (axis b) (derivativeIn (axis a) φ) x

theorem mesh_component_faces {ι : Type} [Fintype ι] (cell : ι → AffineCell)
    (hd : Pairwise (Disjoint on fun q => interior (cell q).physicalSimplex))
    (hSize : ∀ q, 0<(cell q).h)
    (k : ComponentField) (g : Coord → EdgeMetric Coord)
    (hReg : ∀ q i j, (fun x => k x i j) =ᵐ[volume.restrict (cell q).physicalSimplex]
      (fun _ => interpolant (cell q) g (axis i) (axis j)))
    (φ : Coord → ℝ) (hφ : ContDiff ℝ 2 φ) (a b i j : Fin 4) :
    (∫ x in ⋃ q, (cell q).physicalSimplex, k x i j*derivativeIn (axis b) (derivativeIn (axis a) φ) x) =
      ∑ q : ι, interpolant (cell q) g (axis i) (axis j) *
        (cell q).faceTestFlux (axis b) (derivativeIn (axis a) φ) := by
  let ψ := derivativeIn (axis b) (derivativeIn (axis a) φ)
  let D := fun q => (cell q).physicalSimplex
  have hψ : Continuous ψ :=
    ((directional_contDiff_one hφ (axis a)).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hmeas (q : ι) : NullMeasurableSet (D q) volume :=
    (cell q).physicalSimplex_compact.measurableSet.nullMeasurableSet
  have hDisj : Pairwise (AEDisjoint volume on D) :=
    fun q r h => affineCells_AEDisjoint _ _ (hd h)
  have hEq (q : ι) : (fun x => k x i j*ψ x) =ᵐ[volume.restrict (D q)]
      (fun x => interpolant (cell q) g (axis i) (axis j)*ψ x) := by
    filter_upwards [hReg q i j] with x hx
    rw [hx]
  have hInt (q : ι) : IntegrableOn (fun x => k x i j*ψ x) (D q) :=
    (ContinuousOn.integrableOn_compact (cell q).physicalSimplex_compact
      (continuous_const.mul hψ).continuousOn).congr (hEq q).symm
  have hUnion : IntegrableOn (fun x => k x i j*ψ x) (⋃ q, D q) :=
    integrableOn_finite_iUnion.2 hInt
  change (∫ x in ⋃ q, D q, k x i j*ψ x) = _
  rw [integral_iUnion_ae hmeas hDisj hUnion,tsum_fintype]
  apply Finset.sum_congr rfl
  intro q _
  rw [integral_congr_ae (hEq q),integral_const_mul]
  rw [(cell q).directional_boundary (hSize q) (axis b) (derivativeIn (axis a) φ)
    (directional_contDiff_one hφ (axis a))]
  rfl

theorem mesh_weak_distribution_faces {ι : Type} [Fintype ι] (cell : ι → AffineCell)
    (hd : Pairwise (Disjoint on fun q => interior (cell q).physicalSimplex))
    (hSize : ∀ q, 0<(cell q).h)
    (k : ComponentField) (g : Coord → EdgeMetric Coord) (η : Fin 4 → Fin 4 → ℝ)
    (hReg : ∀ q i j, (fun x => k x i j) =ᵐ[volume.restrict (cell q).physicalSimplex]
      (fun _ => interpolant (cell q) g (axis i) (axis j)))
    (φ : Coord → ℝ) (hφ : ContDiff ℝ 2 φ) :
    weakFlatScalarOn (⋃ q, (cell q).physicalSimplex) η k φ =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        ∑ q : ι, weight η a b i j * interpolant (cell q) g (axis i) (axis j) *
          (cell q).faceTestFlux (axis b) (derivativeIn (axis a) φ) := by
  unfold weakFlatScalarOn
  simp_rw [mesh_component_faces cell hd hSize k g hReg φ hφ,Finset.mul_sum,mul_assoc]

end
end SAQG.Sections.Gravity.ReggeInterpolation
