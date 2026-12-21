import Gravity.Section08ActualRetainedStrictBootstrap
import Gravity.Section08ActualPartialLinearCollarScale
import Gravity.Section08ActualPartialAtlasLimits
import Gravity.Section08ActualPartialPhysicalPathPopulation
import Gravity.Section08ActualPartialMomentPopulation
import Gravity.Section08ActualPartialAreaPopulation
import Gravity.Section08ActualPartialLinearScale

/-! Source-driven nonlinear retained star. Use actual compact flat
Gram and true geodesic tube to derive strict original tangent
nondegeneracy before applying the angle and proper-area estimates. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Metric MeasureTheory AffineStar SimplexStokes GeodesicBVP
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 3900000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {n : ℕ}
variable {K : Q n→Prop} {Ψ : Coord→Coord}

private theorem flat_normalized_primitive_size {I : Type} [Fintype I] {P : PhysicalNormalPlane}
    (X : I→PlaneIncidence P) (a : ℝ) (ha : 0<a) (size : ∀ i,(X i).after.h≤a) :
    ‖flatNormalizedCircuitData X a‖≤‖flatPairContinuous‖ := by
  have W := actual_partial_frozen_normalized_near X a ha size (0:EdgeMetric Coord)
  have H : normalizedConstantMetricData X a (0:EdgeMetric Coord)=0 := by
    funext i j k
    exact mul_zero _
  have N : (0:EdgeMetric Coord)-flatPairContinuous= -flatPairContinuous := by
    ext u v
    change (0:ℝ)-flatPairContinuous u v=-(flatPairContinuous u v)
    exact zero_sub _
  rw [H,zero_sub,N,norm_neg,ContinuousLinearMap.opNorm_neg] at W
  exact W

theorem actual_partial_physical_star_data_bootstraps_original_strictness
    (Star : ℕ) (Cg μ Ab Rest RefB Lg Rem Csp Kconn M Csh Nn Nco κ Λ : ℝ)
    (hμ : 0<μ) (hAb : 0≤Ab) (hRest : 0≤Rest) (hRef : 0≤RefB) (hLg : 0≤Lg) (hRem : 0≤Rem)
    (hSp : 0≤Csp) (hConn : 0≤Kconn) (hM : 0≤M) (_hCsh : 0≤Csh)
    (hNn : 0≤Nn) (hNco : 0≤Nco) (hκ : 0≤κ) (Λ0 : 0≤Λ) :
    ∃ ε>0,∃ δ₀>0,∃ B : ActualPartialPhysicalConstants,
      B.star=Star ∧ B.Cg=Cg ∧ B.μ=μ ∧ B.Ab=Ab ∧ ∀ δ>0,δ≤δ₀ →
      ∀ (P : ActualOrientedLocalMesh R n K Ψ) (G : PhysicalGeodesicHistory R) (t : ℝ)
        (h : {h : H n // OriginalFullStarRetained R n K h})
        (g : Coord→EdgeMetric Coord) (Γ : Coord→Connection Coord) (x : Coord) (a r : ℝ),
        (0 < a) → (0 ≤ r) → (a ≤ r) → (r ≤ 1) → (RefB*r^2 ≤ ε) → (RefB*r^2+B.Step*a*r ≤ δ) →
        let X := P.rechartedIncidence h.1 h.2
        let F := P.rechartedPlane h.1 h.2
        let θdata := fun y=>g y-g x
        ((R.registry n).walk h.1).length≤Star→
        (∀ i,(X i).after.h≤a)→
        (∀ i,actualCircuitWedgeGramMap X (finRotate _) a i (flatNormalizedCircuitData X a)∈compactWedgeClass Cg μ)→
        (∀ i k l,‖a*(X i).after.directionCoeffs (normalizedWedgeFrame F a (X i).ray (X (finRotate _ i)).ray k) l‖≤Ab)→
        0<F.triangle.gram.det→(∀ k,‖F.centeredRestFrame a k‖≤Rest)→‖F.triangle.tangent‖≤2*a→
        Continuous g→(∀ y u v,g y u v=g y v u)→(frozenCovectorMatrix (g x)).det≠0→
        ‖g x-flatPairContinuous‖≤RefB*r^2→
        (∀ i j k t,t∈Icc (0:ℝ) 1→‖g ((X i).after.along j k t)-g x‖≤Lg*a*r)→
        (∀ i j k t,t∈Icc (0:ℝ) 1→‖affineTaylorResidual g x ((X i).after.along j k t)‖≤Rem*a^2)→
        (Csp*a)*(Kconn*r)≤1→
        (∀ i j k,ActualRetainedEdgeNormalTube P G h.1 h.2 t g Γ (Csp*a) (Kconn*r) M i j k)→
        ∀ (patch : Set Coord),Convex ℝ patch→
        ActualIndexedLocalHingeCollarScale X x patch a Csh Nn Nco Λ→
        Continuous (affineTaylorResidual θdata x)→DifferentiableAt ℝ θdata x→
        (∀ y∈patch,DifferentiableAt ℝ θdata y)→
        (∀ u v,∀ y∈patch,‖fderiv ℝ (fun z=>θdata z u v) y-fderiv ℝ (fun z=>θdata z u v) x‖≤κ*a*‖u‖*‖v‖)→
        Nonempty (ActualPartialStarPhysicalData P G t h g x a r δ B) := by
  obtain ⟨ε,ePos,frozen⟩ := actual_partial_uniform_frozen_from_primitive_margins Cg μ Ab Rest hμ hAb hRest
  obtain ⟨δ₀,δ₀p,bootstrap⟩ := actual_original_retained_tangent_strict_from_normalized_nearness (R:=R) (n:=n) (K:=K) (Ξ:=Ψ) Cg μ Ab hμ hAb
  let Geo := (M+4)*Csp^4*Kconn^2
  let Step := Geo+Lg
  let Limit := ‖flatPairContinuous‖+RefB+Step
  let AreaDelta := (13/4:ℝ)*Limit/Real.sqrt μ*(RefB+Step)
  let FlatArea := ‖flatPairContinuous‖*4*(volume : Measure (Ref 2)).real (solid 2)
  let AreaB := FlatArea+AreaDelta
  let LinB := (Star:ℝ)*(κ*(48*Csh^2+Λ)*Nn*Nco)
  have Geo0 : 0≤Geo := by unfold Geo; positivity
  have Step0 : 0≤Step := add_nonneg Geo0 hLg
  have Limit0 : 0≤Limit := by unfold Limit; positivity
  have ADel0 : 0≤AreaDelta := by unfold AreaDelta; positivity
  have A0 : 0≤AreaB := by unfold AreaB FlatArea; positivity
  have L0 : 0≤LinB := by unfold LinB; positivity
  let B : ActualPartialPhysicalConstants := ⟨Star,Cg,μ,Ab,Step,RefB,Rem,Geo,AreaB,AreaDelta,LinB,hμ,hAb,Step0,hRef,hRem,Geo0,A0,ADel0,L0⟩
  refine ⟨ε,ePos,δ₀,δ₀p,B,rfl,rfl,rfl,rfl,?_⟩
  intro δ δPos δs P G t h g Γ x a r ha hr ar r₁ small fit X F θdata card shapes primitive coeff hdet rest ht cg sym nd close stLip tailLip tubesSmall tubes
    patch cv geom hCR hc hd derivativeDrift
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have path (i : Fin (((R.registry n).walk h.1).length)) j k :
      |G.squaredEdges n (R.incidentCell n h.1 i) t j k-physicalMoment (X i).after g j k|≤Geo*a^4*r^2 :=
    (actual_retained_original_squared_edge_energy_error P G h.1 h.2 t g Γ (Csp*a) (Kconn*r) M
      (by positivity) (by positivity) tubesSmall i j k (tubes i j k)).trans_eq (by unfold Geo; ring)
  have pathd := original_actual_retained_normalized_path_difference P G h.1 h.2 t a r Geo ha Geo0 g cg x path
  have moment := actual_partial_normalized_original_increment X a r Geo Lg ha hr Geo0 hLg ar r₁ shapes g x _ stLip pathd
  have fro := frozen X (finRotate _) (G.pos n h.1) ((R.registry n).headIndex h.1) a ha shapes primitive coeff hdet rest
    (g x) (sym x) nd (close.trans small)
  have flatData := flat_normalized_primitive_size X a ha shapes
  let l := originalRetainedNormalizedEnergy G n h.1 t a
  let flat := flatNormalizedCircuitData X a
  let base := normalizedConstantMetricData X a (g x)
  have baseNear : ‖base-flat‖≤RefB*r^2 := (actual_partial_frozen_normalized_near X a ha shapes (g x)).trans close
  have near : ‖l-flat‖≤δ₀ := by
    rw [show l-flat=(l-base)+(base-flat) by abel]
    exact ((norm_add_le _ _).trans ((add_le_add moment baseNear).trans_eq (add_comm _ _))).trans (fit.trans δs)
  have strict := bootstrap P G h.1 h.2 t a ha primitive coeff near
  have e : ‖l-flat‖≤(RefB+Step)*r^2 := by
    rw [show l-flat=(l-base)+(base-flat) by abel]
    have A1 : Step*a*r≤Step*r^2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ar Step0) hr).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add (moment.trans A1) baseNear)).trans_eq (by ring)
  have lb : ‖l‖≤Limit := by
    rw [show l=(l-flat)+flat from sub_add_cancel l flat |>.symm]
    exact ((norm_add_le _ _).trans (add_le_add e flatData)).trans (by
      unfold Limit
      have E := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr r₁ 2) (add_nonneg hRef Step0)
      nlinarith only [E])
  have fB : ‖flat‖≤Limit := flatData.trans (by unfold Limit; linarith)
  have pD := (primitive ((R.registry n).headIndex h.1)).2.1
  let i := (R.registry n).headIndex h.1
  change μ≤|wedgeTangentDet (F.flatNormalizedWedgeGram (X i).after a (X i).ray (X (finRotate _ i)).ray)| at pD
  rw [F.flatNormalizedWedgeGram_tangent_det _ a ha.ne' (X i).after_size,
    abs_of_pos (div_pos hdet (pow_pos ha _))] at pD
  have area := actual_retained_same_hinge_proper_area_error P G h.1 h.2 t a r Limit μ (RefB+Step)
    ha Limit0 hμ lb fB pD e strict
  have flatArea : F.triangle.properArea≤FlatArea*a^2 := by
    refine F.triangle.area_tangent_bound.trans ?_
    unfold FlatArea
    have S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ht 2) (norm_nonneg flatPairContinuous))
      (show 0≤(volume : Measure (Ref 2)).real (solid 2) by positivity)
    exact S.trans_eq (by ring)
  have largeArea : |G.hingeArea n h.1 t|≤AreaB*a^2 := by
    rw [show G.hingeArea n h.1 t=(G.hingeArea n h.1 t-F.triangle.properArea)+F.triangle.properArea by abel]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg F.triangle.properArea_nonnegative]
    exact (add_le_add (area.trans (by
      have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr r₁ 2) (mul_nonneg ADel0 (sq_nonneg a))
      simpa only [AreaDelta,one_pow,mul_one] using H)) flatArea).trans_eq (by unfold AreaB; ring)
  have stTail := actual_partial_normalized_affine_tail X a ha shapes g cg x Rem hRem tailLip
  have cp : Continuous θdata := by
    have htrans : LipschitzWith 1 (fun z : EdgeMetric Coord=>z-g x) := by
      apply LipschitzWith.of_dist_le_mul
      intro y z
      rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
      rw [show (y-g x)-(z-g x)=y-z by abel]
    exact htrans.continuous.comp cg
  have sθ (y u v : Coord) : θdata y u v=θdata y v u := by
    change g y u v-g x u v=g y v u-g x v u
    rw [sym y u v,sym x u v]
  have lin := actual_indexed_partial_star_linear_defect_collar_scale_two X (finRotate _)
    (ActualOrientedLocalMesh.original_active_star_closed R n P h.1 h.2 one)
    θdata x patch a Csh Nn Nco κ Λ geom hκ cv cp hCR hc hd derivativeDrift sθ
  have L : (Fintype.card (Fin (((R.registry n).walk h.1).length)) : ℝ)≤(Star:ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast card
  have lin' : |P.activeChartDefect 1 θdata h|≤LinB*a^2 := lin.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right L (by positivity)) (sq_nonneg a))
  exact ⟨⟨ha,card,strict,G.orientation_registered n h.1,primitive,coeff,hdet.ne',fro,
    fderiv ℝ g x,FlatDevelopedJet.metric_fderiv_symmetric g x
      (by have H := hc.add (differentiableAt_const (g x)); convert H using 1; funext y; exact (sub_add_cancel (g y) (g x)).symm) sym,
    fit,baseNear,moment,stTail,path,largeArea,area,lin'⟩⟩

#print axioms actual_partial_physical_star_data_bootstraps_original_strictness
end
end SAQG.Sections.Gravity.ReggeInterpolation
