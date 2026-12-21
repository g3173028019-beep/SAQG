import Gravity.Section08TransportedLocalWeakFlux
import Gravity.Section08ActualFrozenAffine
import Gravity.Section08UniformAtlasHingeTaylor

/-! Both actual frozen cancellations and the uniform nonlinear
Taylor estimate on one physically closed star. The active chart
does not have to pretend that unrelated halo stars are closed.
The input array l consists of actual normalized squared edges;
its normalization and discrepancy are visible in the hypotheses. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory Metric AffineStar SimplexStokes SAQG.Sections.Gravity
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2450000

variable {I : Type} [Fintype I] {P : PhysicalNormalPlane}

structure ActualLocalFrozenCircuit (X : I→PlaneIncidence P) (next : Equiv.Perm I)
    (a : ℝ) (g : EdgeMetric Coord) : Prop where
  symmetric : ∀ u v,g u v=g v u
  det : (frozenCovectorMatrix g).det≠0
  length_domain : normalizedConstantMetricData X a g∈normalizedCircuitDomain X next a
  tangent_det : tangentPairDet (edgeMetricBilinForm g)
    (P.triangle.tangent (refAxis 0)) (P.triangle.tangent (refAxis 1))≠0
  rest_cone : let G := edgeMetricBilinForm g
    P.constantSchur G ⟨1,0⟩ ⟨1,0⟩<0 ∧
    0<P.constantSchur G ⟨0,1⟩ ⟨0,1⟩ -
      (P.constantSchur G ⟨1,0⟩ ⟨0,1⟩)^2/P.constantSchur G ⟨1,0⟩ ⟨1,0⟩
  ray_spacelike : ∀ i,0<P.constantSchur (edgeMetricBilinForm g) (X i).ray (X i).ray

theorem actual_active_star_original_frozen_value_zero
    (X : I→PlaneIncidence P) (next : Equiv.Perm I) (pos : I→Bool)
    (a : ℝ) (ha : a≠0) (g : EdgeMetric Coord)
    (signs : ∀ i,if pos i then 0<SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray<0)
    (frozen : ActualLocalFrozenCircuit X next a g) :
    actualNormalizedLengthDefect X next pos a (normalizedConstantMetricData X a g)=0 := by
  have hO (i : I) :
      if pos i then 0≤SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray≤0 := by
    cases c : pos i
    · have E := signs i
      simp [c] at E
      simpa using E.le
    · have E := signs i
      simp [c] at E
      simpa using E.le
  have hD (i : I) : a^2 • normalizedConstantMetricData X a g i=(X i).after.constantSquaredEdge (edgeMetricBilinForm g) := by
    change a^2 • ((a^2)⁻¹ • (X i).after.constantSquaredEdge (edgeMetricBilinForm g))=_
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ha),one_smul]
  unfold actualNormalizedLengthDefect
  simp_rw [hD]
  exact indexed_constant_metric_length_wedges_zero X next pos (edgeMetricBilinForm g) frozen.symmetric
    frozen.rest_cone.1 frozen.rest_cone.2 frozen.ray_spacelike hO

theorem actual_active_star_original_remainder_from_literal_controls
    (Star : ℕ) (Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB : ℝ)
    (hμ : 0<μ) (hAb : 0≤Ab) (hStep : 0≤Step) (hRef : 0≤RefB)
    (hRem : 0≤Rem) (hGeo : 0≤Geo) (hArea : 0≤AreaB) (hDel : 0≤AreaDelta) (hLin : 0≤LinB) :
    ∃ δ>0,∃ K≥0,∀ {I : Type} [Fintype I] {P : PhysicalNormalPlane}
      (X : I→PlaneIncidence P) (next : Equiv.Perm I) (pos : I→Bool)
      (a r : ℝ),0<a→0≤r→Fintype.card I≤Star→
      (∀ i,actualCircuitWedgeGramMap X next a i (flatNormalizedCircuitData X a)∈compactWedgeClass Cg μ)→
      (∀ i k l,‖a*(X i).after.directionCoeffs (normalizedWedgeFrame P a (X i).ray (X (next i)).ray k) l‖≤Ab)→
      (∀ i,(X i).after=(X (next i)).before)→
      (∀ i,if pos i then 0<SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
        else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray<0)→
      P.triangle.gram.det≠0→
      ∀ (g : EdgeMetric Coord) (_frozen : ActualLocalFrozenCircuit X next a g)
      (B : FlatDevelopedJet.LinearStrain) (c : Coord) (_sym : ∀ x u v,B x u v=B x v u)
      (p : Coord→EdgeMetric Coord) (l : I→EdgeData) (area flatArea : ℝ),
      let base := normalizedConstantMetricData X a g
      let α := normalizedPhysicalMomentDirection X a (actualAffineStrain 0 B c)
      let M := normalizedPhysicalMomentDirection X a p
      let θ := -(∑ i : I,(X i).transition p)
      RefB*r^2+Step*a*r≤δ→
      ‖base-flatNormalizedCircuitData X a‖≤RefB*r^2→
      ‖l-base‖≤Step*a*r→‖M-α‖≤Rem*a^2→‖l-base-M‖≤Geo*a^2*r^2→
      |area|≤AreaB*a^2→|area-flatArea|≤AreaDelta*a^2*r^2→|θ|≤LinB*a^2 →
      |2*area*actualNormalizedLengthDefect X next pos a l-2*flatArea*θ|≤(K*r^2)*a^4 := by
  obtain ⟨δ,hδ,allOrders⟩ := actual_circuit_uniform_physical_Gram_taylor_ball Cg μ Ab hμ hAb
  obtain ⟨L,hL,HL⟩ := allOrders 1
  obtain ⟨J,hJ,HJ⟩ := allOrders 2
  let K1 := (Star:ℝ)*L
  let K2 := (Star:ℝ)*J
  let Kθ := K2*Step^2/2+K1*Geo+K2*RefB*Rem
  let K := 2*(AreaB*Kθ+AreaDelta*LinB)
  have hK2 : 0≤K2 := by dsimp [K2]; positivity
  have hKθ : 0≤Kθ := by dsimp [Kθ,K1,K2]; positivity
  refine ⟨δ,hδ,K,by dsimp [K]; positivity,?_⟩
  intro I inst P X next pos a r ha hr card primitive coeff same signs geom g frozen B c sym p l area flatArea
    base α M θ fit near inc tail path size ad lin
  let U := actualCircuitPhysicalGramDomain X next a
  let flat := flatNormalizedCircuitData X a
  let f := actualNormalizedLengthDefect X next pos a
  let rem := M-α
  let geo := l-base-M
  let d := α+rem+geo
  let Kball := closedBall flat δ
  have H₁ x (hx : x∈Kball) := HL X next pos a ha.ne' flat primitive coeff x hx
  have H₂ x (hx : x∈Kball) := HJ X next pos a ha.ne' flat primitive coeff x hx
  have hc : (Fintype.card I:ℝ)≤(Star:ℝ) := by exact_mod_cast card
  have hU : IsOpen U := actualCircuitPhysicalGramDomain_isOpen X next a
  have hKU : Kball⊆U := fun _ hx=>(H₁ _ hx).1
  have hf : ContDiffOn ℝ 2 f U := actualNormalizedLengthDefect_contDiffOn_physicalGram X next pos a ha.ne' 2
  have dEq : d=l-base := by unfold d rem geo; abel
  have hbase : base∈Kball := mem_closedBall.2 (by
    rw [dist_eq_norm]
    exact near.trans (by nlinarith [mul_nonneg (mul_nonneg hStep ha.le) hr]))
  have hseg : ∀ v∈Icc (0:ℝ) 1,base+v • d∈Kball := by
    intro v hv
    apply mem_closedBall.2
    rw [dist_eq_norm,show base+v • d-flat=(base-flat)+v • d by abel]
    have hdir : ‖v • d‖≤Step*a*r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hv.2).trans (by rw [dEq]; exact inc)
    exact ((norm_add_le _ _).trans (add_le_add near hdir)).trans fit
  have hFirst : ‖fderiv ℝ f base‖≤K1 := by
    rw [←norm_iteratedFDeriv_one]
    exact (H₁ _ hbase).2.trans (mul_le_mul_of_nonneg_right hc hL)
  have hSecond : ∀ x∈Kball,‖iteratedFDeriv ℝ 2 f x‖≤K2 :=
    fun x hx=>(H₂ x hx).2.trans (mul_le_mul_of_nonneg_right hc hJ)
  have det : let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1)
      flatPair x x*flatPair y y-(flatPair x y)^2≠0 := by
    have E : P.triangle.gram.det=flatPair (P.triangle.tangent (refAxis 0)) (P.triangle.tangent (refAxis 0))*
        flatPair (P.triangle.tangent (refAxis 1)) (P.triangle.tangent (refAxis 1))-
        (flatPair (P.triangle.tangent (refAxis 0)) (P.triangle.tangent (refAxis 1)))^2 := by
      rw [Matrix.det_fin_two]
      simp only [ProperParam.gram_apply,←flatPair_apply]
      rw [flatPair_comm (P.triangle.tangent (refAxis 1)) (P.triangle.tangent (refAxis 0)),pow_two]
    dsimp only
    rwa [←E]
  have affine :
      fderiv ℝ f base α=0 ∧ fderiv ℝ f flat α=0 :=
    ⟨actualNormalizedLengthDefect_annihilates_affine_at_frozen X next pos a ha.ne' g frozen.symmetric
      B c sym frozen.det geom same signs frozen.tangent_det frozen.rest_cone frozen.ray_spacelike frozen.length_domain,
      actualNormalizedLengthDefect_annihilates_affine_at_eta X next pos a ha.ne' 0 B c sym same signs det⟩
  have hθ := strict_branch_nonlinear_defect_error f U Kball hU (convex_closedBall _ _)
    hKU hf base flat α rem geo hbase (mem_closedBall_self hδ.le)
    (actual_active_star_original_frozen_value_zero X next pos a ha.ne' g signs frozen)
    a r K2 Step RefB Rem Geo ha.le hr hK2 hStep hRef hRem hGeo hSecond hseg
    (by rw [show α+rem+geo=d from rfl,dEq]; exact inc) near tail path affine
  rw [show base+(α+rem+geo)=l by rw [show α+rem+geo=d from rfl,dEq]; abel,
    show α+rem=M by unfold rem; abel,
    actualNormalizedLengthDefect_fderiv_moments X next pos a ha.ne' p same signs det] at hθ
  have err : |f l-θ|≤Kθ*a^2*r^2 := hθ.trans (by dsimp only [Kθ]; gcongr)
  have Z := weighted_hinge_error area flatArea (f l) θ 1 a r Kθ AreaDelta AreaB LinB 1
    ⟨ha.le,hr,hKθ,hDel,hArea,hLin,zero_le_one⟩ size ad err lin (by norm_num)
  change |2*area*f l-2*flatArea*θ|≤_
  rw [mul_assoc (2:ℝ) area,mul_assoc (2:ℝ) flatArea]
  have H : |2*(area*f l)-2*(flatArea*θ)|≤K*a^4*r^2 := by
    simpa only [K,mul_one] using Z
  exact H.trans_eq (by ring)

#print axioms actual_active_star_original_frozen_value_zero
#print axioms actual_active_star_original_remainder_from_literal_controls
end
end SAQG.Sections.Gravity.ReggeInterpolation
