import Gravity.Section08ActualNormalizedInverse
import Gravity.Section08ActualNormalMeshPopulation
import Gravity.Section08ActualPartialQuantitativeCells

/-! Shape-regular preservation for the exact center-normalized chart,
not merely its unnormalized quadratic precursor. The frozen master
frame and the actual nonlinear coordinate correction each contribute
their own verified finite secant error. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP SimplexStokes
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 700

theorem actual_normalized_inverse_residual_secants
    (γ : Connection Coord) (c : Coord) (r τ : ℝ) (hr : 0<r) (τ0 : 0≤τ) (small : ‖γ‖*r≤1/4)
    (J : Coord≃L[ℝ]Coord) (j : ‖(J.symm : Coord→L[ℝ]Coord)‖≤2)
    (near : ‖(J : Coord→L[ℝ]Coord)-ContinuousLinearMap.id ℝ Coord‖≤τ)
    (Ξ : Coord→Coord)
    (eq : ∀ y∈closedBall c (r/4),(quadraticMetricChart γ c ∘ J.symm) (Ξ y)=y)
    (size : ∀ y∈closedBall c (r/4),‖Ξ y‖≤2*‖y-c‖) :
    ∀ y∈closedBall c (r/4),∀ z∈closedBall c (r/4),
      ‖Ξ y-Ξ z-(y-z)‖≤(4/3:ℝ)*(τ+‖γ‖*r)*‖y-z‖ := by
  intro y hy z hz
  let u := J.symm (Ξ y)
  let v := J.symm (Ξ z)
  let f := quadraticMetricChart γ c
  let J₀ := (J : Coord→L[ℝ]Coord)-ContinuousLinearMap.id ℝ Coord
  have s (x : Coord) (hx : x∈closedBall c (r/4)) : ‖J.symm (Ξ x)‖≤r := by
    have H : ‖x-c‖≤r/4 := mem_closedBall_iff_norm.mp hx
    exact (((J.symm : Coord→L[ℝ]Coord).le_opNorm _).trans
      (mul_le_mul j (size x hx) (norm_nonneg _) (by norm_num))).trans (by linarith only [H])
  have fu : f u=y := eq y hy
  have fv : f v=z := eq z hz
  have co := quadraticMetricChart_coLip γ c u v r (s y hy) (s z hz)
  change (1-‖γ‖*r)*‖u-v‖≤‖f u-f v‖ at co
  rw [fu,fv] at co
  have sep : ‖u-v‖≤(4/3:ℝ)*‖y-z‖ := by
    have W := (mul_le_mul_of_nonneg_right (show (3/4:ℝ)≤1-‖γ‖*r by linarith only [small])
      (norm_nonneg (u-v))).trans co
    linarith only [W]
  have E : Ξ y-Ξ z-(y-z)=J₀ (u-v)-(f u-f v-(u-v)) := by
    change Ξ y-Ξ z-(y-z)=(J (u-v)-(u-v))-(f u-f v-(u-v))
    rw [map_sub,show J u=Ξ y from J.apply_symm_apply _,show J v=Ξ z from J.apply_symm_apply _,fu,fv]
    abel
  rw [E]
  calc
    _≤‖J₀ (u-v)‖+‖f u-f v-(u-v)‖ := norm_sub_le _ _
    _≤τ*‖u-v‖+‖γ‖*r*‖u-v‖ :=
      add_le_add ((J₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right near (norm_nonneg _)))
        (quadraticMetricChart_actual_residual_secants γ c u v r (s y hy) (s z hz))
    _=(τ+‖γ‖*r)*‖u-v‖ := (add_mul _ _ _).symm
    _≤(τ+‖γ‖*r)*((4/3:ℝ)*‖y-z‖) :=
      mul_le_mul_of_nonneg_left sep (add_nonneg τ0 (mul_nonneg (ContinuousLinearMap.opNorm_nonneg γ) hr.le))
    _=_ := by ring

variable {Q T E H : ℕ→Type}

theorem original_quantitative_mesh_from_normalized_master_secants
    (R : PhysicalFiniteRefinement Q T E H) (m C : ℝ) (hm : 0<m) (C0 : 0≤C)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C) :
    ∃ ε>0,∃ μ>0,∃ B>0,∀ (n : ℕ) (K : Q n→Prop) (Ξ : Coord→Coord) (c : Coord) (r d : ℝ),
      (0≤d) → 4*C*d≤ε →
      (∀ q : {q : Q n // K q},∀ j u,m*(R.cell n q.1).S.h^2*‖u‖^2≤
        lorentz (((R.cell n q.1).S.boundaryProperParam j).tangent u) (((R.cell n q.1).S.boundaryProperParam j).tangent u))→
      (∀ q : {q : Q n // K q},∀ j,(R.cell n q.1).S.vertex j∈closedBall c (r/4)) →
      (∀ y∈closedBall c (r/4),∀ z∈closedBall c (r/4),‖Ξ y-Ξ z-(y-z)‖≤d*‖y-z‖) →
      ∃ P : ActualOrientedLocalMesh R n K Ξ,
        (∀ q s,s∈Icc (0:ℝ) 1→(P.cellPath q s).S.h=B*(R.cell n q.1).S.h) ∧
        (∀ q s,s∈Icc (0:ℝ) 1→∀ j v,μ*(P.cellPath q s).S.h^2*‖v‖^2≤
          lorentz (((P.cellPath q s).S.boundaryProperParam j).tangent v)
            (((P.cellPath q s).S.boundaryProperParam j).tangent v)) := by
  obtain ⟨e,ep,μ,μp,B,Bp,M⟩ := original_actual_oriented_quantitative_restricted_mesh R m hm
  refine ⟨e,ep,μ,μp,B,Bp,?_⟩
  intro n K Ξ c r d d0 ds margin V sec
  apply M n K Ξ margin
  intro q
  exact ((R.cell n q.1).S.actual_registered_vertex_drift_from_residual_secants (R.cell n q.1).size_pos
    Ξ C d C0 d0 (shape n q.1) (fun i=>sec _ (V q (some i)) _ (V q none))).trans ds

#print axioms actual_normalized_inverse_residual_secants
#print axioms original_quantitative_mesh_from_normalized_master_secants
end
end SAQG.Sections.Gravity.ReggeInterpolation
