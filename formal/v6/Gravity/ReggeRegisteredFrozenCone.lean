import Gravity.ReggeUniformRestCone
import Gravity.ReggeRegisteredNormalBounds

/-! Apply the uniform rest-cone neighborhood to the actual anchor of
each registered hinge in the same strictly admissible refinement.
The metrics are frozen constant forms in a common coordinate chart.
The two auxiliary marks are the already registered future/space axes,
while the tangential lower margin comes from the same actual wedge. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Metric AffineStar SimplexStokes
noncomputable section
set_option maxHeartbeats 1550000

def PhysicalNormalPlane.centeredRestFrame (P : PhysicalNormalPlane) (a : ℝ) : Fin 4→Coord :=
  normalizedWedgeFrame P a ⟨1,0⟩ ⟨0,1⟩

theorem UniformCausalShape.uniform_registered_frozen_rest_cone
    {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
    (Ash : UniformCausalShape R) (G : PhysicalGeodesicHistory R) (C : ℝ) (hC : 0<C)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    ∃ ε>0,∀ n h (g : EdgeMetric Coord),‖g-flatPairContinuous‖≤ε →
      let D := R.registry n
      let P := physicalAnchor D.A (D.ref h)
      metricGramByPhysicalFrame (P.centeredRestFrame (D.localHingeScale h)) g∈restConeStrict := by
  obtain ⟨Cg,μ,A,hμ,hA,hGeom,hCoeff⟩ := Ash.uniform_flat_primitive_wedges G C hC shape
  obtain ⟨M,N,hM,hN,normal,conormal⟩ := Ash.registered_normal_conormal_bounds C hC shape
  let B := max 2 (max M N)
  have hBtwo : 2≤B := le_max_left _ _
  have hB : 0≤B := (by norm_num : (0:ℝ)≤2).trans hBtwo
  obtain ⟨ε,hε,F⟩ := uniform_nearby_frozen_rest_cones (flatPairContinuous:=flatPairContinuous) (‖flatPairContinuous‖*B^2) μ B hμ hB
  refine ⟨ε,hε,?_⟩
  intro n h g hg D P
  let i := D.headIndex h
  let X := D.indexedIncidence h
  let a := D.localHingeScale h
  let S := (X i).after
  let e₀ : NVec ℝ := ⟨1,0⟩
  let e₁ : NVec ℝ := ⟨0,1⟩
  let w := P.centeredRestFrame a
  have ha : 0<a := D.localHingeScale_pos h
  have hS : 0<S.h := (X i).after_size
  have he : D.ref h∈D.walk h := (D.covers h _).2 (D.ref_on_hinge h)
  have hN0 : ‖P.n‖≤M := normal n h (D.ref h) he
  have hN1 : ‖P.m‖≤N := conormal n h (D.ref h) he
  have hT : ‖P.triangle.tangent‖≤2*a := D.triangle_tangent_le_localHingeScale h
  have hSpoke (k : Fin 2) : ‖a⁻¹ • P.triangle.tangent (refAxis k)‖≤2 := by
    have ht := (P.triangle.tangent.le_opNorm (refAxis k)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (refAxis_norm_le_one k)).trans hT)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr ha.le)).trans_eq (by field_simp [ha.ne'])
  have hw (k : Fin 4) : ‖w k‖≤B := by
    fin_cases k
    · exact (hSpoke 0).trans hBtwo
    · exact (hSpoke 1).trans hBtwo
    · change ‖P.physical e₀‖≤B
      have E : P.physical e₀=P.n := by simp [e₀,PhysicalNormalPlane.physical]
      rw [E]
      exact hN0.trans ((le_max_left M N).trans (le_max_right 2 _))
    · change ‖P.physical e₁‖≤B
      have E : P.physical e₁=P.m := by simp [e₁,PhysicalNormalPlane.physical]
      rw [E]
      exact hN1.trans ((le_max_right M N).trans (le_max_right 2 _))
  let M₀ := metricGramByPhysicalFrame w flatPairContinuous
  have hGram : M₀=P.flatNormalizedWedgeGram S a e₀ e₁ := by
    funext k l
    exact (P.flatNormalizedWedgeGram_apply S a ha.ne' hS e₀ e₁ k l).symm
  have hb : ‖M₀‖≤‖flatPairContinuous‖*B^2 := by
    have b := metricGramByPhysicalFrame_dist_bound w flatPairContinuous 0 B hB hw
    have E : metricGramByPhysicalFrame w 0=0 := rfl
    have hsub : ‖flatPairContinuous-(0:EdgeMetric Coord)‖=‖flatPairContinuous‖ :=
      congrArg (fun v : EdgeMetric Coord => ‖v‖) (sub_zero flatPairContinuous)
    rw [E,dist_zero_right,hsub,mul_comm] at b
    exact b
  have hGeom' := (hGeom n h i).2.1
  change μ≤|wedgeTangentDet (P.flatNormalizedWedgeGram S a (X i).ray (X (finRotate _ i)).ray)| at hGeom'
  rw [P.flatNormalizedWedgeGram_tangent_det S a ha.ne' hS] at hGeom'
  have hP := D.anchorTriangle_gram_pos h
  change 0<P.triangle.gram.det at hP
  have hPD : 0<P.triangle.gram.det/a^4 := div_pos hP (pow_pos ha _)
  have hD : μ≤wedgeTangentDet M₀ := by
    rw [hGram,P.flatNormalizedWedgeGram_tangent_det S a ha.ne' hS]
    simpa only [abs_of_pos hPD] using hGeom'
  have hPacked : wedgeNormalPacket M₀=((-1:ℝ),1,0) := by
    rw [hGram,P.flatNormalizedWedgeGram_packet S a ha.ne' hS]
    norm_num [e₀,e₁,eta]
  have hFlat : M₀∈compactRestReference (‖flatPairContinuous‖*B^2) μ :=
    ⟨by simpa only [mem_closedBall,dist_zero_right] using hb,hD,hPacked⟩
  exact F w g hw hFlat hg

#print axioms UniformCausalShape.uniform_registered_frozen_rest_cone
end
end SAQG.Sections.Gravity.ReggeInterpolation
