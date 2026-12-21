import Gravity.Section08ActualPartialGramPopulation
import Gravity.Section08ActualPartialStarTaylor
import Gravity.ReggeUniformFrozenValue

/-! No global target registry is required to open the true nearby frozen
constant-metric branch. Absolute cone and tangent comparisons follow
from the actual partial star's strict flat shape and bounded rest frame. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Metric AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 3700000

variable {I : Type} [Fintype I] {P : PhysicalNormalPlane}

theorem actual_partial_frozen_normalized_near (X : I→PlaneIncidence P) (a : ℝ) (ha : 0<a)
    (size : ∀ i,(X i).after.h≤a) (g : EdgeMetric Coord) :
    ‖normalizedConstantMetricData X a g-flatNormalizedCircuitData X a‖≤‖g-flatPairContinuous‖ := by
  let p := g-flatPairContinuous
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2
  intro j
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2
  intro k
  let S := (X i).after
  let e := S.vertex k-S.vertex j
  have hE := (S.side_length_le j k).trans (size i)
  have E : ‖p e e‖≤‖p‖*a*a :=
    ((p e).le_opNorm e).trans (mul_le_mul
      ((p.le_opNorm e).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg p))) hE (norm_nonneg _) (by positivity))
  change ‖(a^2)⁻¹*g e e-(a^2)⁻¹*flatPair e e‖≤‖p‖
  rw [←mul_sub,show g e e-flatPair e e=p e e from rfl,norm_mul,Real.norm_of_nonneg (by positivity : 0≤(a^2)⁻¹)]
  exact (mul_le_mul_of_nonneg_left E (by positivity)).trans_eq (by field_simp [ha.ne'])

theorem actual_partial_uniform_frozen_from_primitive_margins
    (Cg μ Ab L : ℝ) (hμ : 0<μ) (hAb : 0≤Ab) (hL : 0≤L) :
    ∃ ε>0,∀ {I : Type} [Fintype I] {P : PhysicalNormalPlane}
      (X : I→PlaneIncidence P) (next : Equiv.Perm I) (_pos : I→Bool) (_head : I)
      (a : ℝ),0<a→
      (∀ i,(X i).after.h≤a)→
      (∀ i,actualCircuitWedgeGramMap X next a i (flatNormalizedCircuitData X a)∈compactWedgeClass Cg μ)→
      (∀ i k l,‖a*(X i).after.directionCoeffs (normalizedWedgeFrame P a (X i).ray (X (next i)).ray k) l‖≤Ab)→
      0<P.triangle.gram.det→(∀ k,‖P.centeredRestFrame a k‖≤L)→
      ∀ (g : EdgeMetric Coord), (∀ u v,g u v=g v u)→(frozenCovectorMatrix g).det≠0→
      ‖g-flatPairContinuous‖≤ε→ActualLocalFrozenCircuit X next a g := by
  obtain ⟨δ,hδ,W⟩ := actual_circuit_uniform_physical_Gram_taylor_ball Cg μ Ab hμ hAb
  obtain ⟨_,_,Hball⟩ := W 0
  obtain ⟨s,hs,Hrest⟩ := uniform_nearby_frozen_rest_cones (‖flatPairContinuous‖*L^2) μ L hμ hL
  refine ⟨min δ s,lt_min hδ hs,?_⟩
  intro I inst P X next pos head a ha size prim coeff hp hw g sym nondeg near
  let K := (X head).after
  let γ := edgeMetricBilinForm g
  let ℓ := normalizedConstantMetricData X a g
  let u := P.triangle.tangent (refAxis 0)
  let v := P.triangle.tangent (refAxis 1)
  have ex (i : I) : a^2 • ℓ i=(X i).after.constantSquaredEdge γ := by
    change a^2 • ((a^2)⁻¹ • (X i).after.constantSquaredEdge γ)=_
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),one_smul]
  have ball : ℓ∈closedBall (flatNormalizedCircuitData X a) δ := by
    rw [mem_closedBall,dist_eq_norm]
    exact (actual_partial_frozen_normalized_near X a ha size g).trans (near.trans (min_le_left _ _))
  have Hdom : ℓ∈normalizedCircuitDomain X next a :=
    (physical_circuit_domain_eq_normalized_actual X next a ha.ne') ▸ (Hball X next pos a ha.ne' _ prim coeff ℓ ball).1
  have wedge (i : I) : a^2 • ℓ i∈P.strictEdgeWedge (X i).after (X i).ray (X (next i)).ray := mem_iInter.mp Hdom i
  have tD : tangentPairDet γ u v≠0 := by
    have H := (wedge head).1
    rw [ex] at H
    let b := metricFromSquaredEdges K (K.constantSquaredEdge γ)
    change b u u*b v v-(b u v)^2≠0 at H
    have E (x y : Coord) : b x y=γ x y := metricFromSquaredEdges_constant K (X head).after_size γ sym x y
    rwa [E u u,E v v,E u v] at H
  have rays (i : I) : 0<P.constantSchur γ (X i).ray (X i).ray := by
    have H := (wedge i).2.2.1
    change 0<P.actualEdgeSchur (X i).after (a^2 • ℓ i) (X i).ray (X i).ray at H
    rw [ex,P.actualConstantSchur (X i).after (X i).after_size γ sym] at H
    exact H
  let e₀ : NVec ℝ := ⟨1,0⟩
  let e₁ : NVec ℝ := ⟨0,1⟩
  let F := P.centeredRestFrame a
  let M := metricGramByPhysicalFrame F flatPairContinuous
  have hb : ‖M‖≤‖flatPairContinuous‖*L^2 := by
    have D := metricGramByPhysicalFrame_dist_bound F flatPairContinuous 0 L hL hw
    have Z : metricGramByPhysicalFrame F 0=0 := rfl
    have Z' : ‖flatPairContinuous-(0:EdgeMetric Coord)‖=‖flatPairContinuous‖ :=
      congrArg (fun v : EdgeMetric Coord=>‖v‖) (sub_zero flatPairContinuous)
    rw [Z,dist_zero_right,Z',mul_comm] at D
    exact D
  have gram : M=P.flatNormalizedWedgeGram K a e₀ e₁ := by
    funext i j
    exact (P.flatNormalizedWedgeGram_apply K a ha.ne' (X head).after_size e₀ e₁ i j).symm
  have dt := (prim head).2.1
  change μ≤|wedgeTangentDet (P.flatNormalizedWedgeGram K a (X head).ray (X (next head)).ray)| at dt
  rw [P.flatNormalizedWedgeGram_tangent_det K a ha.ne' (X head).after_size] at dt
  have kG : μ≤wedgeTangentDet M := by
    rw [gram,P.flatNormalizedWedgeGram_tangent_det K a ha.ne' (X head).after_size]
    rwa [abs_of_pos (div_pos hp (pow_pos ha _))] at dt
  have pG : wedgeNormalPacket M=((-1:ℝ),1,0) := by
    rw [gram,P.flatNormalizedWedgeGram_packet K a ha.ne' (X head).after_size]
    norm_num [e₀,e₁,eta]
  have hF : M∈compactRestReference (‖flatPairContinuous‖*L^2) μ :=
    ⟨by simpa only [mem_closedBall,dist_zero_right] using hb,kG,pG⟩
  have rest := Hrest F g hw hF (near.trans (min_le_right _ _))
  have pack := P.rest_frame_packet_eq_constantSchur K (X head).after_size a ha.ne' g sym
  have hA0 := congrArg Prod.fst pack
  have hB0 := congrArg (fun z : WedgePacket => z.2.2) pack
  have hC0 := congrArg (fun z : WedgePacket => z.2.1) pack
  change wedgeSchur (metricGramByPhysicalFrame F g) 2 2=P.constantSchur γ e₀ e₀ at hA0
  change wedgeSchur (metricGramByPhysicalFrame F g) 2 3=P.constantSchur γ e₀ e₁ at hB0
  change wedgeSchur (metricGramByPhysicalFrame F g) 3 3=P.constantSchur γ e₁ e₁ at hC0
  refine ⟨sym,nondeg,Hdom,tD,?_,rays⟩
  change P.constantSchur γ e₀ e₀<0 ∧ 0<P.constantSchur γ e₁ e₁-(P.constantSchur γ e₀ e₁)^2/P.constantSchur γ e₀ e₀
  rw [←hA0,←hB0,←hC0]
  exact rest.2

#print axioms actual_partial_frozen_normalized_near
#print axioms actual_partial_uniform_frozen_from_primitive_margins
end
end SAQG.Sections.Gravity.ReggeInterpolation
