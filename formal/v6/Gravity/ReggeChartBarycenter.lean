import Gravity.ReggeHingeQuadrature

/-! Localized sampled tests are evaluated at true points of proper
hinges. The affine image of a registered barycentric sample after a
smooth coordinate change differs from its actual smooth image by a
controlled ordinary coordinate interpolation error. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 850000

def ProperParam.affineVertexImage (P : ProperParam 2) (Ψ : Coord→Coord) (y : Ref 2) : Coord :=
  ∑ i : Option (Fin 2), baryWeight y i • Ψ (P.vertex i)

theorem barycentric_partition_nonnegative {n : ℕ} {y : Ref n} (hy : y∈solid n)
    (i : Option (Fin n)) : 0≤baryWeight y i := by
  cases i with
  | none => exact height_nonneg hy
  | some j => exact hy.1 j

theorem reference_vertex_in_solid {n : ℕ} (j : Option (Fin n)) :
    simplexRefVertex j∈solid n := by
  rw [solid_eq_vertexHull]
  exact subset_convexHull ℝ _ ⟨j,rfl⟩

theorem ProperParam.affineVertexImage_sub_true_bound (P : ProperParam 2) (Ψ : Coord→Coord)
    (y : Ref 2) (hy : y∈solid 2) (L : ℝ) (hL : 0≤L)
    (hΨ : ∀ i : Option (Fin 2),
      ‖Ψ (P.vertex i)-Ψ (P.embed y)‖≤L*‖P.vertex i-P.embed y‖) :
    ‖P.affineVertexImage Ψ y-Ψ (P.embed y)‖≤L*‖P.tangent‖ := by
  have he : (∑ i : Option (Fin 2),baryWeight y i • Ψ (P.embed y))=Ψ (P.embed y) := by
    rw [←Finset.sum_smul,baryWeight_total,one_smul]
  unfold ProperParam.affineVertexImage
  rw [←he,←Finset.sum_sub_distrib]
  simp only [←smul_sub]
  have hf (i : Option (Fin 2)) : ‖Ψ (P.vertex i)-Ψ (P.embed y)‖≤L*‖P.tangent‖ :=
    (hΨ i).trans (mul_le_mul_of_nonneg_left
      (P.sampled_distance (reference_vertex_in_solid i) hy) hL)
  calc
    _ ≤ ∑ i : Option (Fin 2),‖baryWeight y i • (Ψ (P.vertex i)-Ψ (P.embed y))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Option (Fin 2),baryWeight y i*(L*‖P.tangent‖) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := barycentric_partition_nonnegative hy i
      rw [norm_smul,Real.norm_of_nonneg hi]
      exact mul_le_mul_of_nonneg_left (hf i) hi
    _ = _ := by rw [←Finset.sum_mul,baryWeight_total,one_mul]

theorem ProperParam.sampled_test_chart_interpolation_error (P : ProperParam 2)
    (Ψ : Coord→Coord) (test : Coord→ℝ) (y : Ref 2) (hy : y∈solid 2)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hΨ : ∀ i : Option (Fin 2),
      ‖Ψ (P.vertex i)-Ψ (P.embed y)‖≤A*‖P.vertex i-P.embed y‖)
    (hTest : ∀ x y,|test x-test y|≤B*‖x-y‖) :
    |test (P.affineVertexImage Ψ y)-test (Ψ (P.embed y))|≤B*A*‖P.tangent‖ := by
  exact (hTest _ _).trans ((mul_le_mul_of_nonneg_left
    (P.affineVertexImage_sub_true_bound Ψ y hy A hA hΨ) hB).trans_eq (by ring))

end
end SAQG.Sections.Gravity.ReggeInterpolation
