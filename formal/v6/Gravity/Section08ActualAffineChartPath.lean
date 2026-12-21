import Gravity.Section08ActualChartedStarAssembly
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! The physical affine interpolation from the actual original vertex
positions to the true coordinate images stays in the spacelike class
when the normalized chart derivative is sufficiently close to identity.
This constructs the genuine continuous face and apex path later used
to carry branch signs; no arbitrary interpolation of angle data. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2400000

def actualAffineChartPath (Ψ : Coord→Coord) (s : ℝ) (x : Coord) : Coord :=
  (1-s) • x+s • Ψ x

theorem AffineCell.actual_vertexJacobian_identity (S : AffineCell) (h : 0<S.h) :
    S.vertexJacobian id=ContinuousLinearMap.id ℝ Coord := by
  apply ContinuousLinearMap.ext
  intro x
  rw [S.vertexJacobian_apply]
  change (∑ i : Fin 4,S.directionCoeffs x i • (S.vertex (some i)-S.vertex none))=x
  simp_rw [S.physical_spoke]
  exact S.direction_expansion h x

theorem AffineCell.actual_vertexJacobian_chart_path (S : AffineCell) (h : 0<S.h)
    (Ψ : Coord→Coord) (s : ℝ) :
    S.vertexJacobian (actualAffineChartPath Ψ s)=
      (1-s) • (ContinuousLinearMap.id ℝ Coord)+s • S.vertexJacobian Ψ := by
  have e : S.vertexJacobian (actualAffineChartPath Ψ s)=
      (1-s) • S.vertexJacobian id+s • S.vertexJacobian Ψ := by
    apply ContinuousLinearMap.ext
    intro x
    change S.vertexJacobian (actualAffineChartPath Ψ s) x=
      (1-s) • S.vertexJacobian id x+s • S.vertexJacobian Ψ x
    simp only [S.vertexJacobian_apply,actualAffineChartPath,Finset.smul_sum]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [id]
    module
  rw [e,S.actual_vertexJacobian_identity h]

theorem AffineCell.actual_vertexJacobian_chart_path_drift (S : AffineCell) (h : 0<S.h)
    (Ψ : Coord→Coord) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    ‖S.vertexJacobian (actualAffineChartPath Ψ s)-ContinuousLinearMap.id ℝ Coord‖≤
      ‖S.vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord‖ := by
  rw [S.actual_vertexJacobian_chart_path h]
  have E : (1-s) • ContinuousLinearMap.id ℝ Coord + s • S.vertexJacobian Ψ-
      ContinuousLinearMap.id ℝ Coord=s • (S.vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord) := by module
  rw [E,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

theorem AffineCell.actual_boundary_tangent_of_same_vertex_image (S S' : AffineCell)
    (h : 0<S.h) (Ψ : Coord→Coord) (vertex : ∀ j,S'.vertex j=Ψ (S.vertex j)) (j : Vtx) :
    (S'.boundaryProperParam j).tangent=
      (S.vertexJacobian Ψ).comp (S.boundaryProperParam j).tangent := by
  let P := S.boundaryProperParam j
  let Q := S'.boundaryProperParam j
  have axes (i : Fin 3) : Q.tangent (refAxis i)=S.vertexJacobian Ψ (P.tangent (refAxis i)) := by
    rw [←P.vertex_spoke,←Q.vertex_spoke]
    change (S'.boundaryProperParam j).vertex (some i)-(S'.boundaryProperParam j).vertex none=
      S.vertexJacobian Ψ ((S.boundaryProperParam j).vertex (some i)-(S.boundaryProperParam j).vertex none)
    simp only [S'.actual_boundary_proper_vertex_label,S.actual_boundary_proper_vertex_label,vertex,
      S.vertexJacobian_edge h]
  apply ContinuousLinearMap.ext
  intro v
  change Q.tangent v=S.vertexJacobian Ψ (P.tangent v)
  rw [←refAxis_sum v]
  simp only [map_sum,map_smul,axes]

theorem actual_spacelike_cell_path_from_identity (m : ℝ) (hm : 0<m) :
    ∃ ε>0,∃ μ>0,∃ B>0,∀ (S : SpacelikeCell4) (Ψ : Coord→Coord),
      (∀ j u,m*S.S.h^2*‖u‖^2≤lorentz ((S.S.boundaryProperParam j).tangent u)
        ((S.S.boundaryProperParam j).tangent u))→
      ‖S.S.vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord‖≤ε →
      ∃ C : ℝ→SpacelikeCell4,
        (∀ s∈Icc (0:ℝ) 1,∀ j,(C s).S.vertex j=actualAffineChartPath Ψ s (S.S.vertex j)) ∧
        (∀ s∈Icc (0:ℝ) 1,(C s).S.h=B*S.S.h) ∧
        (∀ s∈Icc (0:ℝ) 1,∀ j v,μ*(C s).S.h^2*‖v‖^2≤lorentz (((C s).S.boundaryProperParam j).tangent v)
          (((C s).S.boundaryProperParam j).tangent v)) ∧
        (∀ j,ContinuousOn (fun s=>((C s).S.boundaryProperParam j).tangent) (Icc (0:ℝ) 1)) := by
  classical
  obtain ⟨ε,hε,μ,hμ,B,hB,active⟩ := original_actual_normal_chart_spacelike_cells m 1 1 hm one_pos zero_le_one
  refine ⟨ε,hε,μ,hμ,B,hB,?_⟩
  intro S Ψ old drift
  have O (s : ℝ) (hs : s∈Icc (0:ℝ) 1) := active (ContinuousLinearMap.id ℝ Coord) S.S
    (actualAffineChartPath Ψ s) flatPairContinuous ContinuousLinearMap.norm_id_le
    (fun x=>by simp) (fun _=>rfl) S.size_pos old ((S.S.actual_vertexJacobian_chart_path_drift S.size_pos Ψ s hs).trans drift)
  let C : ℝ→SpacelikeCell4 := fun s=>if hs : s∈Icc (0:ℝ) 1 then Classical.choose (O s hs) else S
  have E (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      ∀ j,(C s).S.vertex j=actualAffineChartPath Ψ s (S.S.vertex j) := by
    obtain ⟨J,_,V,_,_⟩ := Classical.choose_spec (O s hs)
    unfold C
    rw [dite_eq_left hs]
    exact V
  refine ⟨C,E,?_,?_,?_⟩
  · intro s hs
    obtain ⟨J,_,_,V,_⟩ := Classical.choose_spec (O s hs)
    unfold C
    rw [dite_eq_left hs]
    exact V
  · intro s hs
    obtain ⟨J,_,_,_,V⟩ := Classical.choose_spec (O s hs)
    unfold C
    rw [dite_eq_left hs]
    exact V
  · intro j
    have W : Continuous (fun s : ℝ=>(1-s) • (ContinuousLinearMap.id ℝ Coord)+s • S.S.vertexJacobian Ψ) := by
      fun_prop
    refine (W.clm_comp_const (S.S.boundaryProperParam j).tangent).continuousOn.congr ?_
    intro s hs
    change ((C s).S.boundaryProperParam j).tangent=
      ((1-s) • ContinuousLinearMap.id ℝ Coord+s • S.S.vertexJacobian Ψ).comp
        (S.S.boundaryProperParam j).tangent
    rw [S.S.actual_boundary_tangent_of_same_vertex_image (C s).S S.size_pos (actualAffineChartPath Ψ s) (E s hs) j,
      S.S.actual_vertexJacobian_chart_path S.size_pos Ψ s]

#print axioms AffineCell.actual_vertexJacobian_chart_path
#print axioms AffineCell.actual_boundary_tangent_of_same_vertex_image
#print axioms actual_spacelike_cell_path_from_identity
end
end SAQG.Sections.Gravity.ReggeInterpolation
