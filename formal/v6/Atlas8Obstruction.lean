import Atlas8

/-! §8. The old comparison order has a geometric consequence stronger
than loss of a positive reference bound. All sufficiently fine tested
hinges would have exactly flat frozen metrics in these fixed coordinates.
This is a pointwise statement at the samples, not a statement about vanishing
curvature or about points outside their closure. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory AffineStar SimplexStokes GeodesicBVP
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 840
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem normalized_frozen_edge_injectivity {I : Type} {F : PhysicalNormalPlane}
    (X : I→PlaneIncidence F) (i : I) (s : ℝ) (sp : 0<s) (g : EdgeMetric Coord)
    (sym : ∀ u v,g u v=g v u)
    (agree : normalizedConstantMetricData X s g=flatNormalizedCircuitData X s) :
    g=flatPairContinuous := by
  rw [←normalizedConstantMetricData_flat] at agree
  let S := (X i).after
  have E := congrArg (fun z : I→EdgeData=>s^2 • z i) agree
  simp only [normalizedConstantMetricData,smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 sp.ne'),one_smul] at E
  ext u v
  have e : S.constantSquaredEdge (edgeMetricBilinForm g)=S.constantSquaredEdge (edgeMetricBilinForm flatPairContinuous) := E
  have q := metricFromSquaredEdges_constant S (X i).after_size (edgeMetricBilinForm g) sym u v
  rw [e,metricFromSquaredEdges_constant S (X i).after_size (edgeMetricBilinForm flatPairContinuous) (fun a b=>flatPair_comm a b)] at q
  exact q.symm

theorem registered_fixed_radius_forces_eventual_flat_samples
    {G : PhysicalGeodesicHistory R} {t : ℝ} {z : ∀ n,H n→Ref 2} {a : ℕ→ℝ}
    {r b : ℝ} {B : ActualPartialPhysicalConstants}
    {c : Coord} {Ξ : Coord→Coord} {g : Coord→EdgeMetric Coord} {u w : Coord→ℝ}
    (rp : 0<r) (sym : ∀ x y z,g x y z=g x z y)
    (all : ∀ δ>0,Nonempty (ActualRegisteredLocalComparison G t z a r δ b B c Ξ g u w)) :
    ∀ᶠ n in atTop,∀ h : H n,u (R.hingeSample z n h)≠0→
      g (Ξ (R.hingeSample z n h))=flatPairContinuous := by
  by_cases seen : ∃ᶠ n in atTop,∃ h : H n,u (R.hingeSample z n h)≠0
  · have zero := registered_fixed_radius_forces_zero_reference rp seen all
    obtain ⟨P⟩ := all 1 one_pos
    filter_upwards [P.active,P.physical] with n act phys h used
    let rH := act h used
    obtain ⟨Y⟩ := phys ⟨h,rH⟩ used
    have near := Y.baseNear
    dsimp only at near
    rw [zero,zero_mul] at near
    have eq := sub_eq_zero.mp (norm_le_zero_iff.mp near)
    exact normalized_frozen_edge_injectivity (P.mesh n |>.rechartedIncidence h rH)
      ((R.registry n).headIndex h) _ Y.aPos _ (sym _) eq
  · have empty := not_frequently.mp seen
    filter_upwards [empty] with n none h test
    exact (none ⟨h,test⟩).elim

#print axioms normalized_frozen_edge_injectivity
#print axioms registered_fixed_radius_forces_eventual_flat_samples
end
end SAQG.Sections.Gravity.ReggeInterpolation
