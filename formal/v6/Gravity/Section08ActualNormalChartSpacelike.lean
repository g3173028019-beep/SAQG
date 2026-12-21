import Gravity.Section08TransportedFacetMargin

/-! Same-vertex reconstruction is an actual spacelike cell, with one
margin and physical scale across the family, under the source's
frozen strict facet margin and quantitative chart derivative input. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem original_actual_normal_chart_spacelike_cells
    (m d D : ℝ) (hm : 0<m) (hd : 0<d) (hD : 0≤D) :
    ∃ ε>0,∃ μ>0,∃ B>0,∀ (N : Coord→L[ℝ] Coord) (S : AffineCell) (Ψ : Coord→Coord)
      (G : EdgeMetric Coord),
      ‖N‖≤D→(∀ v,d*‖v‖≤‖N v‖)→(∀ x,G x x=flatPair (N x) (N x))→
      0<S.h→(∀ j v,m*S.h^2*‖v‖^2≤G ((S.boundaryProperParam j).tangent v) ((S.boundaryProperParam j).tangent v))→
      ‖S.vertexJacobian Ψ-N‖≤ε →
      ∃ (S' : SpacelikeCell4) (J : Coord≃L[ℝ] Coord),
        (J : Coord→L[ℝ] Coord)=S.vertexJacobian Ψ ∧
        (∀ i,S'.S.vertex i=Ψ (S.vertex i)) ∧ S'.S.h=B*S.h ∧
        (∀ j v,μ*S'.S.h^2*‖v‖^2≤lorentz ((S'.S.boundaryProperParam j).tangent v)
          ((S'.S.boundaryProperParam j).tangent v)) := by
  let B := D+1
  let C := ‖flatPairContinuous‖*(B+D)*9
  let ε := min (min 1 (d/2)) (m/(2*(C+1)))
  let μ := m/(2*B^2)
  have Bpos : 0<B := by unfold B; linarith
  have C0 : 0≤C := by unfold C; positivity
  have Cpos : 0<2*(C+1) := by linarith
  have εpos : 0<ε := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have εd : ε<d := by
    have E := (min_le_left (min 1 (d/2)) (m/(2*(C+1)))).trans (min_le_right 1 (d/2))
    linarith
  have ε1 : ε≤1 := (min_le_left _ _).trans (min_le_left _ _)
  have εC : ε*(2*(C+1))≤m := (le_div_iff₀ Cpos).mp (min_le_right _ _)
  have μpos : 0<μ := by unfold μ; positivity
  refine ⟨ε,εpos,μ,μpos,B,Bpos,?_⟩
  intro N S Ψ G nbound lower inertial hS old drift
  obtain ⟨J,Jlaw,_⟩ := exists_equiv_of_linear_lower (S.vertexJacobian Ψ) (d-ε) (sub_pos.mpr εd)
    (linear_norm_lower_of_close _ N d ε drift lower)
  have Jnorm : ‖(J : Coord→L[ℝ] Coord)‖≤B := by
    rw [Jlaw]
    have E : S.vertexJacobian Ψ=(S.vertexJacobian Ψ-N)+N := by abel
    rw [E]
    unfold B
    exact (norm_add_le _ _).trans ((add_le_add drift nbound).trans (by linarith))
  have room : μ*B^2+‖flatPairContinuous‖*ε*(B+D)*(3:ℝ)^2≤m := by
    have E : μ*B^2=m/2 := by unfold μ; field_simp [Bpos.ne']
    have F : ‖flatPairContinuous‖*ε*(B+D)*(3:ℝ)^2=ε*C := by unfold C; ring
    rw [E,F]
    nlinarith only [εC,εpos.le]
  have driftJ : ‖(J : Coord→L[ℝ] Coord)-N‖≤ε := by rwa [Jlaw]
  have bound := original_transported_facet_preserves_quantitative_strict_margin S Ψ J N B D ε 3 m μ Bpos
    hD εpos.le (by norm_num) Jnorm nbound driftJ μpos room G inertial old
    S.original_actual_boundary_tangent_bound
  let S' := S.transportCell Ψ J B Bpos Jnorm
  let Sp := actual_spacelike_cell_of_transported_margin S' (mul_pos Bpos hS) μ μpos bound
  exact ⟨Sp,J,Jlaw,fun i=>S.transportCell_vertex Ψ J B Bpos Jnorm hS Jlaw i,rfl,bound⟩

#print axioms original_actual_normal_chart_spacelike_cells
end
end SAQG.Sections.Gravity.ReggeInterpolation
