import Gravity.ReggePhysicalCircuitUniformTaylor
import Gravity.ReggeNearbyMetricMargins

/-! The physical normalized Gram ball is an open neighborhood in the
original actual edge-length branch; its Schur packet is not a separate
formal angle. This can be used for the constant-metric affine-strain
cancellation at the exact base used in the Taylor proof. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
noncomputable section
set_option maxHeartbeats 1000000

theorem normalized_physical_wedge_tangent_det (P : PhysicalNormalPlane) (S : AffineCell)
    (a : ℝ) (u v : NVec ℝ) (l : EdgeData) :
    wedgeTangentDet (normalizedPhysicalGram S a (normalizedWedgeFrame P a u v) l)=
      (a⁻¹)^4*P.edgeTangentDet S (a^2 • l) := by
  have h0 : normalizedWedgeFrame P a u v 0=a⁻¹ • P.triangle.tangent (refAxis 0) := rfl
  have h1 : normalizedWedgeFrame P a u v 1=a⁻¹ • P.triangle.tangent (refAxis 1) := rfl
  simp only [wedgeTangentDet,PhysicalNormalPlane.edgeTangentDet,normalizedPhysicalGram_apply,h0,h1,
    metricFromSquaredEdges_smul_left,metricFromSquaredEdges_smul_right]
  ring

theorem normalized_physical_wedge_packet (P : PhysicalNormalPlane) (S : AffineCell)
    (a : ℝ) (ha : a≠0) (u v : NVec ℝ) (l : EdgeData) :
    wedgeNormalPacket (normalizedPhysicalGram S a (normalizedWedgeFrame P a u v) l)=
      P.edgeGramPacket S u v (a^2 • l) := by
  have h0 : normalizedWedgeFrame P a u v 0=a⁻¹ • P.triangle.tangent (refAxis 0) := rfl
  have h1 : normalizedWedgeFrame P a u v 1=a⁻¹ • P.triangle.tangent (refAxis 1) := rfl
  have h2 : normalizedWedgeFrame P a u v 2=P.physical u := rfl
  have h3 : normalizedWedgeFrame P a u v 3=P.physical v := rfl
  simp only [wedgeNormalPacket,wedgeSchur,wedgeScalarSchur_matches_physical,
    normalizedPhysicalGram_apply,h0,h1,h2,h3,metricFromSquaredEdges_smul_left,
    metricFromSquaredEdges_smul_right,←mul_assoc,←pow_two]
  rw [scalarSchur_rescale_tangent _ _ _ _ _ _ _ _ _ (inv_ne_zero ha),
    scalarSchur_rescale_tangent _ _ _ _ _ _ _ _ _ (inv_ne_zero ha),
    scalarSchur_rescale_tangent _ _ _ _ _ _ _ _ _ (inv_ne_zero ha)]
  rfl

variable {I : Type} {P : PhysicalNormalPlane}

theorem physical_circuit_domain_eq_normalized_actual (X : I→PlaneIncidence P)
    (next : Equiv.Perm I) (a : ℝ) (ha : a≠0) :
    actualCircuitPhysicalGramDomain X next a=normalizedCircuitDomain X next a := by
  ext l
  simp only [actualCircuitPhysicalGramDomain,normalizedCircuitDomain,mem_iInter,mem_preimage]
  apply forall_congr'
  intro i
  let S := (X i).after
  let u := (X i).ray
  let v := (X (next i)).ray
  let M := normalizedPhysicalGram S a (normalizedWedgeFrame P a u v) (l i)
  change M∈wedgeStrict ↔ a^2 • l i∈P.strictEdgeWedge S u v
  simp only [wedgeStrict,PhysicalNormalPlane.strictEdgeWedge,mem_ofPred_eq]
  rw [show wedgeTangentDet M=(a⁻¹)^4*P.edgeTangentDet S (a^2 • l i) from
    normalized_physical_wedge_tangent_det P S a u v (l i)]
  rw [show wedgeNormalPacket M=P.edgeGramPacket S u v (a^2 • l i) from
    normalized_physical_wedge_packet P S a ha u v (l i)]
  exact and_congr (mul_ne_zero_iff_left (pow_ne_zero _ (inv_ne_zero ha))) Iff.rfl

theorem PhysicalNormalPlane.normalized_constant_metric_wedge_gram
    (P : PhysicalNormalPlane) (S : AffineCell) (hs : 0<S.h)
    (a : ℝ) (ha : a≠0) (u v : NVec ℝ)
    (G : EdgeMetric Coord) (hG : ∀ x y,G x y=G y x) (i j : Fin 4) :
    normalizedPhysicalGram S a (normalizedWedgeFrame P a u v)
      ((a^2)⁻¹ • S.constantSquaredEdge (edgeMetricBilinForm G)) i j=
      G (normalizedWedgeFrame P a u v i) (normalizedWedgeFrame P a u v j) := by
  rw [normalizedPhysicalGram_apply,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ha),
    one_smul,metricFromSquaredEdges_constant S hs _ hG,edgeMetricBilinForm_apply]

#print axioms normalized_physical_wedge_tangent_det
#print axioms normalized_physical_wedge_packet
#print axioms physical_circuit_domain_eq_normalized_actual
#print axioms PhysicalNormalPlane.normalized_constant_metric_wedge_gram
end
end SAQG.Sections.Gravity.ReggeInterpolation
