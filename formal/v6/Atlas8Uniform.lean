import Atlas8
import Gravity.Section08ActualNormalizedMeshOccupancy
import Gravity.Section08ActualNormalizedHaloClearance
import Gravity.Section08ActualActiveStarSampleScale
import Gravity.Section08ActualPartialStarStrictPopulation

/-! §8. Uniformize the constants in the imported proof terms, not their
pointwise existential conclusions. The compact class is selected *outside*
the mesh level, retained set and chart. The proof bodies below are adapted
from SAQG_02-12_45f0de4, Section08ActualPartialGramPopulation,
Section08ActualRetainedStrictBootstrap and Section08ActualPartialStarStrictPopulation. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory AffineStar SimplexStokes GeodesicBVP
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 760
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem uniform_retained_primitive
    (A : UniformCausalShape R) (C B μ : ℝ) (hC : 0<C) (hB : 0<B) (hμ : 0<μ)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    ∃ Cg m Ab : ℝ,0<m ∧ 0≤Ab ∧∀ {n : ℕ} {K : Q n→Prop} {Ψ : Coord→Coord} (P : ActualOrientedLocalMesh R n K Ψ) (_G : PhysicalGeodesicHistory R)
      (h : H n) (r : OriginalFullStarRetained R n K h),
      (∀ q,(P.cellPath q 1).S.h=B*(R.cell n q.1).S.h)→
      (∀ q j v,μ*(P.cellPath q 1).S.h^2*‖v‖^2≤
        lorentz (((P.cellPath q 1).S.boundaryProperParam j).tangent v) (((P.cellPath q 1).S.boundaryProperParam j).tangent v))→
      (∀ q : {q : Q n // K q},‖(R.cell n q.1).S.vertexJacobian Ψ-ContinuousLinearMap.id ℝ Coord‖≤1/2)→
      let a := B*(R.registry n).localHingeScale h
      let X := P.rechartedIncidence h r
      ((R.registry n).walk h).length≤A.maxStar ∧ 0<a ∧
      (∀ i,actualCircuitWedgeGramMap X (finRotate _) a i (flatNormalizedCircuitData X a)∈compactWedgeClass Cg m) ∧
      (∀ i k l,‖a*(X i).after.directionCoeffs
        (normalizedWedgeFrame (P.rechartedPlane h r) a (X i).ray (X (finRotate _ i)).ray k) l‖≤Ab) := by
  let C' := max C (C*2*B)
  have C'pos : 0<C' := hC.trans_le (le_max_left _ _)
  have mPos : 0<μ/(81*C'^2) := by positivity
  obtain ⟨Cg,m,Ab,hm,hAb,W⟩ := actual_partial_closed_star_uniform_primitive_Gram C' (μ/(81*C'^2)) C'pos mPos
  refine ⟨Cg,m,Ab,hm,hAb,?_⟩
  intro n K Ψ P G h r scale coercive drift a X
  have aPos : 0<a := mul_pos hB ((R.registry n).localHingeScale_pos h)
  refine ⟨A.star_bound n h,aPos,?_⟩
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have V (q : {q : Q n // K q}) (j : Vtx) : (P.cellPath q 1).S.vertex j=Ψ ((R.cell n q.1).S.vertex j) :=
    by simpa [actualAffineChartPath] using P.same_vertices 1 one q j
  have oldNew (j : Fin (((R.registry n).walk h).length)) :
      (X j).after.h=B*((R.registry n).indexedIncidence h j).after.h := by
    rw [P.original_active_incidence_after_chart h r j,scale,original_active_incidence_after_source h r j]
  have low (j : Fin (((R.registry n).walk h).length)) : (X j).after.h≤a := by
    rw [oldNew]
    exact mul_le_mul_of_nonneg_left ((R.registry n).indexedAfter_size_le_hingeScale h j) hB.le
  have high (j : Fin (((R.registry n).walk h).length)) : a≤C'*(X j).after.h := by
    have E := (R.registry n).indexedAfter_hinge_scale_ratio (R.face n) C hC.le (shape n) h j
    rw [oldNew]
    exact ((mul_le_mul_of_nonneg_left E hB.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hB.le ((R.registry n).indexedIncidence h j).after.h_nonneg))
  have afterShape (j : Fin (((R.registry n).walk h).length)) : ‖((X j).after.frame.symm : Coord→L[ℝ] Coord)‖≤C' := by
    let q := originalActiveIncidenceAfterCarrier h r j
    let S := (R.cell n q.1).S
    have L (x : Coord) : (1/2:ℝ)*‖x‖≤‖S.vertexJacobian Ψ x‖ := by
      simpa only [show (1:ℝ)-1/2=1/2 by norm_num] using linear_norm_lower_of_close _ (ContinuousLinearMap.id ℝ Coord)
        1 (1/2) (drift q) (fun _=>by simp) x
    obtain ⟨J,law,Jn⟩ := exists_equiv_of_linear_lower (S.vertexJacobian Ψ) (1/2) (by norm_num) L
    rw [P.original_active_incidence_after_chart h r j]
    exact (S.same_vertex_image_frame_inverse_bound _ (R.cell n q.1).size_pos Ψ B C 2 hB hC.le (by norm_num)
      J law (scale q) (V q) (shape n q.1) (by simpa using Jn)).trans (le_max_right _ _)
  have strict (j : Fin (((R.registry n).walk h).length)) : SignedGramAngle.orientedArea (X j).ray (X (finRotate _ j)).ray≠0 := by
    have si := G.orientation_registered n h j
    have ne : SignedGramAngle.orientedArea ((R.registry n).indexedIncidence h j).ray
        ((R.registry n).indexedIncidence h (finRotate _ j)).ray≠0 := by
      dsimp only at si
      cases e : G.pos n h j
      · simp only [e,Bool.false_eq_true,ite_false] at si; exact si.ne
      · simp only [e,ite_true] at si; exact si.ne'
    have Q := P.original_oriented_wedge_on_original_branch h r j ne one
    rcases lt_or_gt_of_ne ne with E|E
    · exact (Q.2.mpr E).ne
    · exact (Q.1.mpr E).ne'
  exact W X (finRotate _) a aPos (ActualOrientedLocalMesh.original_active_star_closed R n P h r one)
    strict afterShape high low (fun i=>P.original_active_lower_margins_from_actual_cell h r i a C' μ aPos C'pos hμ coercive (low i) (high i))

theorem uniform_retained_tangent_strict (R : PhysicalFiniteRefinement Q T E H) (C μ A : ℝ) (hμ : 0<μ) (A0 : 0≤A) :
    ∃ δ>0,∀ {n : ℕ} {K : Q n→Prop} {Ξ : Coord→Coord} (P : ActualOrientedLocalMesh R n K Ξ) (G : PhysicalGeodesicHistory R)
      (h : H n) (w : OriginalFullStarRetained R n K h) (t a : ℝ),0<a→
      let X := P.rechartedIncidence h w
      (∀ i,actualCircuitWedgeGramMap X (finRotate _) a i (flatNormalizedCircuitData X a)∈compactWedgeClass C μ)→
      (∀ i k l,‖a*(X i).after.directionCoeffs (normalizedWedgeFrame (P.rechartedPlane h w) a (X i).ray (X (finRotate _ i)).ray k) l‖≤A)→
      ‖originalRetainedNormalizedEnergy G n h t a-flatNormalizedCircuitData X a‖≤δ→
      ∀ i,(actualHingePlane R n h).edgeTangentDet ((R.registry n).indexedIncidence h i).after
        (G.squaredEdges n (R.incidentCell n h i) t)≠0 := by
  obtain ⟨r,r0,strict,_⟩ := compactWedgeClass_uniform_ambient C μ hμ false
  let B := 24*A^2
  have B0 : 0≤B := by unfold B; positivity
  have D : 0<1+B := by linarith only [B0]
  let δ := r/(1+B)
  have rad : B*δ≤r := by
    unfold δ
    rw [←mul_div_assoc,div_le_iff₀ D]
    nlinarith only [r0.le]
  refine ⟨δ,div_pos r0 D,?_⟩
  intro n K Ξ P G h w t a ha X flat coef near i
  let Z := originalRetainedNormalizedEnergy G n h t a
  let L := actualCircuitWedgeGramMap X (finRotate _) a i
  have Lb : ‖L‖≤B :=
    actualCircuitWedgeGramMap_norm_bound X (finRotate _) a A A0 i (coef i)
  have T : L Z∈cthickening r (compactWedgeClass C μ) := by
    apply mem_cthickening_of_dist_le _ (L (flatNormalizedCircuitData X a)) _ _ (flat i)
    rw [dist_eq_norm,←map_sub]
    exact ((L.le_opNorm _).trans (mul_le_mul Lb near (norm_nonneg _) B0)).trans rad
  have S : wedgeTangentDet (L Z)≠0 := (strict T).1
  have e : a^2 • Z i=G.squaredEdges n (R.incidentCell n h i) t := by
    change a^2 • ((a^2)⁻¹ • G.squaredEdges n (R.incidentCell n h i) t)=_
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),one_smul]
  have D := actual_normalized_wedge_tangentDet_read X (finRotate _) a i Z
  change wedgeTangentDet (actualCircuitWedgeGramMap X (finRotate _) a i Z)≠0 at S
  rw [D,e] at S
  have det := actual_same_vertices_edgeTangentDet ((R.registry n).indexedIncidence h i) (X i) Ξ
    (P.recharted_incidence_after_vertices h w i) (P.recharted_triangle_vertices h w)
    (G.squaredEdges n (R.incidentCell n h i) t)
  exact det ▸ (fun h0=>S (by rw [h0,mul_zero]))

private theorem uniform_flat_normalized_primitive_size {I : Type} [Fintype I] {P : PhysicalNormalPlane}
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

theorem uniform_retained_star_physical_data (R : PhysicalFiniteRefinement Q T E H)
    (Star : ℕ) (Cg μ Ab Rest RefB Lg Rem Csp Kconn M Csh Nn Nco κ Λ : ℝ)
    (hμ : 0<μ) (hAb : 0≤Ab) (hRest : 0≤Rest) (hRef : 0≤RefB) (hLg : 0≤Lg) (hRem : 0≤Rem)
    (hSp : 0≤Csp) (hConn : 0≤Kconn) (hM : 0≤M) (_hCsh : 0≤Csh)
    (hNn : 0≤Nn) (hNco : 0≤Nco) (hκ : 0≤κ) (Λ0 : 0≤Λ) :
    ∃ ε>0,∃ δ₀>0,∃ B : ActualPartialPhysicalConstants,
      B.star=Star ∧ B.Cg=Cg ∧ B.μ=μ ∧ B.Ab=Ab ∧ ∀ δ>0,δ≤δ₀ →
      ∀ {n : ℕ} {K : Q n→Prop} {Ψ : Coord→Coord} (P : ActualOrientedLocalMesh R n K Ψ) (G : PhysicalGeodesicHistory R) (t : ℝ)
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
  obtain ⟨δ₀,δ₀p,bootstrap⟩ := uniform_retained_tangent_strict R Cg μ Ab hμ hAb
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
  intro δ δPos δs n K Ψ P G t h g Γ x a r ha hr ar r₁ small fit X F θdata card shapes primitive coeff hdet rest ht cg sym nd close stLip tailLip tubesSmall tubes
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
  have flatData := uniform_flat_normalized_primitive_size X a ha shapes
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

#print axioms uniform_retained_primitive
#print axioms uniform_retained_tangent_strict
#print axioms uniform_retained_star_physical_data
end
end SAQG.Sections.Gravity.ReggeInterpolation
