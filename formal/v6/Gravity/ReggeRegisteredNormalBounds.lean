import Gravity.ReggeUniformFacetNormal
import Gravity.ReggeUniformPrimitiveMeshWedge

/-! The actual inward/outward conormal and future timelike normal on
every registered walk have common physical chart bounds. These are
consequences of the literal same-mesh shape and spacelike conditions,
rather than independent assumptions on the physical transition. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes
noncomputable section
set_option maxHeartbeats 950000

theorem UniformCausalShape.registered_normal_conormal_bounds
    {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
    (Ash : UniformCausalShape R) (C : ℝ) (hC : 0<C)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    ∃ M N : ℝ,0≤M ∧ 0≤N ∧
      (∀ n h e,e∈(R.registry n).walk h→‖((R.registry n).A e.1).normal‖≤M) ∧
      (∀ n h e,e∈(R.registry n).walk h→‖((R.registry n).A e.1).facet.triangleConormal e.2‖≤N) := by
  let m := Ash.margin/(81*C^2)
  let M := (Real.sqrt (85/1000:ℝ))⁻¹*(‖tilt‖+(3^2*‖flatPairContinuous‖*‖tilt‖)/m)
  let N := Real.sqrt (3^2/m)
  have hm : 0<m := div_pos Ash.margin_pos (by positivity)
  have hM : 0≤M := by dsimp only [M]; positivity
  have hN : 0≤N := Real.sqrt_nonneg _
  have both (n : ℕ) (h : H n) (e : T n×TriangleLabel) (he : e∈(R.registry n).walk h) :
      ‖((R.registry n).A e.1).normal‖≤M ∧ ‖((R.registry n).A e.1).facet.triangleConormal e.2‖≤N := by
    let D := R.registry n
    let a := D.localHingeScale h
    let A := D.A e.1
    let F := A.lowerChart e.2
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
    have hf : ActualNormalizedLowerFaceMargins F (lowerLabel e.2) a m := by
      have E := Ash.actual_normalized_margins C hC shape n h i
      dsimp only at E
      change (D.walk h)[i.val]=e at hi
      rw [hi] at E
      exact E
    have ha : 0<a := D.localHingeScale_pos h
    have ht : ‖F.tangent‖≤3*a :=
      F.toProperParam.tangent_norm_le_dimensions a ha.le hf.normalized_spokes
    refine ⟨A.normal_norm_of_lower_facet_coercive e.2 a 3 m ha hm (by norm_num) ht hf.normalized_coercive,?_⟩
    rw [A.conormal_is_lower]
    have hc := F.physical_conormal_norm_sq_of_coercive (lowerLabel e.2) a m 3 hm ht hf.normalized_coercive
    exact (sq_le_sq₀ (norm_nonneg _) hN).1
      (hc.trans_eq (Real.sq_sqrt (by positivity)).symm)
  exact ⟨M,N,hM,hN,fun n h e he => (both n h e he).1,fun n h e he => (both n h e he).2⟩

#print axioms UniformCausalShape.registered_normal_conormal_bounds
end
end SAQG.Sections.Gravity.ReggeInterpolation
