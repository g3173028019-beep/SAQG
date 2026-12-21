import Gravity.ReggeRegisteredFrozenCone
import Gravity.ReggeCircuitDomainIdentification
import Gravity.ReggeHingeCenteredLinearComparison

/-! One ambient neighborhood makes frozen length data and the
explicit projected physical rest frame strictly admissible for every
actual registered hinge. The constant-metric value vanishes on these
actual closed circuits; the independent affine derivative is separate. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 1600000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem PhysicalGeodesicHistory.taylorFrozenLengths_eq_constant
    (G : PhysicalGeodesicHistory R) (n : ℕ) (h : H n) (t : ℝ) (c : Coord) :
    G.taylorFrozenLengths n h t c=
      normalizedConstantMetricData ((R.registry n).indexedIncidence h)
        ((R.registry n).localHingeScale h) (G.g (t,c)) := by
  funext i j k
  rfl

theorem PhysicalNormalPlane.rest_frame_packet_eq_constantSchur
    (P : PhysicalNormalPlane) (S : AffineCell) (hS : 0<S.h) (a : ℝ) (ha : a≠0)
    (g : EdgeMetric Coord) (hG : ∀ u v,g u v=g v u) :
    let z := edgeMetricBilinForm g
    let e₀ : NVec ℝ := ⟨1,0⟩
    let e₁ : NVec ℝ := ⟨0,1⟩
    wedgeNormalPacket (metricGramByPhysicalFrame (P.centeredRestFrame a) g)=
      (P.constantSchur z e₀ e₀,P.constantSchur z e₁ e₁,P.constantSchur z e₀ e₁) := by
  intro z e₀ e₁
  have E : metricGramByPhysicalFrame (P.centeredRestFrame a) g=
      normalizedPhysicalGram S a (normalizedWedgeFrame P a e₀ e₁) ((a^2)⁻¹ • S.constantSquaredEdge z) := by
    funext i j
    exact (P.normalized_constant_metric_wedge_gram S hS a ha e₀ e₁ g hG i j).symm
  rw [E,normalized_physical_wedge_packet P S a ha e₀ e₁,smul_smul,
    mul_inv_cancel₀ (pow_ne_zero _ ha),one_smul]
  unfold PhysicalNormalPlane.edgeGramPacket
  have hz (u v : Coord) : z u v=z v u := hG u v
  simp only [P.actualConstantSchur S hS z hz]

structure PhysicalFrozenTaylorAdmissible (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (t : ℝ) (c : Coord) : Prop where
  length_domain :
    let D := R.registry n
    G.taylorFrozenLengths n h t c∈
      normalizedCircuitDomain (D.indexedIncidence h) (finRotate _) (D.localHingeScale h)
  tangent_det :
    let P := physicalAnchor (R.registry n).A ((R.registry n).ref h)
    tangentPairDet (edgeMetricBilinForm (G.g (t,c)))
      (P.triangle.tangent (refAxis 0)) (P.triangle.tangent (refAxis 1))≠0
  rest_cone :
    let P := physicalAnchor (R.registry n).A ((R.registry n).ref h)
    let γ := edgeMetricBilinForm (G.g (t,c))
    let e₀ : NVec ℝ := ⟨1,0⟩
    let e₁ : NVec ℝ := ⟨0,1⟩
    P.constantSchur γ e₀ e₀<0 ∧
      0<P.constantSchur γ e₁ e₁-(P.constantSchur γ e₀ e₁)^2/P.constantSchur γ e₀ e₀
  ray_spacelike : ∀ i : Fin ((R.registry n).walk h).length,
    let D := R.registry n
    let P := physicalAnchor D.A (D.ref h)
    let v := (D.indexedIncidence h i).ray
    0<P.constantSchur (edgeMetricBilinForm (G.g (t,c))) v v

theorem UniformCausalShape.uniform_actual_frozen_admissibility
    (Ash : UniformCausalShape R) (G : PhysicalGeodesicHistory R) (C : ℝ) (hC : 0<C)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    ∃ ε>0,∀ n h t c,‖G.g (t,c)-flatPairContinuous‖≤ε →
      PhysicalFrozenTaylorAdmissible G n h t c := by
  obtain ⟨Cg,μ,A,hμ,hA,prim,coef⟩ := Ash.uniform_flat_primitive_wedges G C hC shape
  obtain ⟨δ,hδ,all⟩ := actual_circuit_uniform_physical_Gram_taylor_ball Cg μ A hμ hA
  obtain ⟨_,_,Hball⟩ := all 0
  obtain ⟨s,hs,Hrest⟩ := Ash.uniform_registered_frozen_rest_cone G C hC shape
  let ε := min δ s
  have hε : 0<ε := lt_min hδ hs
  refine ⟨ε,hε,?_⟩
  intro n h t c hg
  let D := R.registry n
  let P := physicalAnchor D.A (D.ref h)
  let X := D.indexedIncidence h
  let next := finRotate (D.walk h).length
  let a := D.localHingeScale h
  let i₀ := D.headIndex h
  let ℓ := G.taylorFrozenLengths n h t c
  let g := G.g (t,c)
  let γ := edgeMetricBilinForm g
  let x := P.triangle.tangent (refAxis 0)
  let y := P.triangle.tangent (refAxis 1)
  let e₀ : NVec ℝ := ⟨1,0⟩
  let e₁ : NVec ℝ := ⟨0,1⟩
  have ha : a≠0 := (D.localHingeScale_pos h).ne'
  have hSym : ∀ u v,g u v=g v u := G.metric_symm (t,c)
  have hSγ : ∀ u v,γ u v=γ v u := hSym
  have hgδ : ‖g-flatPairContinuous‖≤δ := hg.trans (min_le_left _ _)
  have hgs : ‖g-flatPairContinuous‖≤s := hg.trans (min_le_right _ _)
  have hL : ℓ=normalizedConstantMetricData X a g := G.taylorFrozenLengths_eq_constant n h t c
  have hD (i : Fin (D.walk h).length) : a^2 • ℓ i=(X i).after.constantSquaredEdge γ := by
    rw [hL]
    change a^2 • ((a^2)⁻¹ • (X i).after.constantSquaredEdge γ) = _
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ha),one_smul]
  have hNear : ℓ∈closedBall (R.taylorFlatLengths n h) δ :=
    mem_closedBall.2 (by rw [dist_eq_norm]; exact (G.frozenLengths_sub_flat_bound n h t c).trans hgδ)
  have hSG : ℓ∈actualCircuitPhysicalGramDomain X next a :=
    (Hball X next (G.pos n h) a ha _ (prim n h) (coef n h) ℓ hNear).1
  have hDom : ℓ∈normalizedCircuitDomain X next a :=
    (physical_circuit_domain_eq_normalized_actual X next a ha) ▸ hSG
  have hW (i : Fin (D.walk h).length) :
      a^2 • ℓ i∈P.strictEdgeWedge (X i).after (X i).ray (X (next i)).ray := mem_iInter.1 hDom i
  have hT : tangentPairDet γ x y≠0 := by
    have hd : P.edgeTangentDet (X i₀).after (a^2 • ℓ i₀)≠0 := (hW i₀).1
    rw [hD i₀] at hd
    let S := (X i₀).after
    let b := metricFromSquaredEdges S (S.constantSquaredEdge γ)
    change b x x*b y y-(b x y)^2≠0 at hd
    have hmetric (u v : Coord) : b u v=γ u v :=
      metricFromSquaredEdges_constant S (X i₀).after_size γ hSγ u v
    rw [hmetric x x,hmetric y y,hmetric x y] at hd
    exact hd
  have hSp (i : Fin (D.walk h).length) :
      0<P.constantSchur γ (X i).ray (X i).ray := by
    have hp : 0<P.actualEdgeSchur (X i).after (a^2 • ℓ i) (X i).ray (X i).ray := (hW i).2.2.1
    rw [hD i,P.actualConstantSchur (X i).after (X i).after_size γ hSγ] at hp
    exact hp
  let M := metricGramByPhysicalFrame (P.centeredRestFrame a) g
  have hR : M∈restConeStrict := Hrest n h g hgs
  have hp : wedgeNormalPacket M=
      (P.constantSchur γ e₀ e₀,P.constantSchur γ e₁ e₁,P.constantSchur γ e₀ e₁) :=
    P.rest_frame_packet_eq_constantSchur (X i₀).after (X i₀).after_size a ha g hSym
  have hA0 : wedgeSchur M 2 2=P.constantSchur γ e₀ e₀ := congrArg Prod.fst hp
  have hB0 : wedgeSchur M 2 3=P.constantSchur γ e₀ e₁ := congrArg (fun z : WedgePacket => z.2.2) hp
  have hC0 : wedgeSchur M 3 3=P.constantSchur γ e₁ e₁ := congrArg (fun z : WedgePacket => z.2.1) hp
  have hCone : P.constantSchur γ e₀ e₀<0 ∧
      0<P.constantSchur γ e₁ e₁-(P.constantSchur γ e₀ e₁)^2/P.constantSchur γ e₀ e₀ := by
    rw [←hA0,←hB0,←hC0]
    exact hR.2
  exact ⟨hDom,hT,hCone,hSp⟩

theorem PhysicalGeodesicHistory.taylorFrozen_defect_zero
    (G : PhysicalGeodesicHistory R) (n : ℕ) (h : H n) (t : ℝ) (c : Coord)
    (B : PhysicalFrozenTaylorAdmissible G n h t c) :
    G.taylorCircuit n h (G.taylorFrozenLengths n h t c)=0 := by
  let D := R.registry n
  let X := D.indexedIncidence h
  let next := finRotate (D.walk h).length
  let a := D.localHingeScale h
  let g := G.g (t,c)
  let γ := edgeMetricBilinForm g
  have ha : a≠0 := (D.localHingeScale_pos h).ne'
  have hO (i : Fin (D.walk h).length) :
      if G.pos n h i then 0≤SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray≤0 := by
    let d := SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
    have strict : if G.pos n h i then 0<d else d<0 := G.orientation_registered n h i
    change if G.pos n h i then 0≤d else d≤0
    by_cases he : G.pos n h i=true
    · rw [ite_eq_left he] at strict ⊢
      exact strict.le
    · rw [ite_eq_right he] at strict ⊢
      exact strict.le
  have hD (i : Fin (D.walk h).length) :
      a^2 • G.taylorFrozenLengths n h t c i=(X i).after.constantSquaredEdge γ := by
    rw [G.taylorFrozenLengths_eq_constant n h t c]
    change a^2 • ((a^2)⁻¹ • (X i).after.constantSquaredEdge γ) = _
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ha),one_smul]
  change actualNormalizedLengthDefect X next (G.pos n h) a (G.taylorFrozenLengths n h t c)=0
  unfold actualNormalizedLengthDefect
  simp_rw [hD]
  exact indexed_constant_metric_length_wedges_zero X next (G.pos n h) γ (G.metric_symm (t,c))
    B.rest_cone.1 B.rest_cone.2 B.ray_spacelike hO

#print axioms PhysicalGeodesicHistory.taylorFrozenLengths_eq_constant
#print axioms PhysicalNormalPlane.rest_frame_packet_eq_constantSchur
#print axioms UniformCausalShape.uniform_actual_frozen_admissibility
#print axioms PhysicalGeodesicHistory.taylorFrozen_defect_zero
end
end SAQG.Sections.Gravity.ReggeInterpolation
