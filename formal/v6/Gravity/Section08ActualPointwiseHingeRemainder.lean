import Gravity.Section08ActualTaylorCancellations

/-! The actual pointwise quartic Taylor remainder is exposed for
partition-of-unity localization. The checked inner numerical estimate
was previously scoped privately inside the summed comparison. Neither
per-chart convergence nor the final radius-to-zero limit is input. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory Metric AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 1550000
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem physical_geodesic_pointwise_weighted_taylor_from_primitive_margins
    (Ashape : UniformCausalShape R) (G : PhysicalGeodesicHistory R)
    (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) (t C μ A F Step RefB Rem Geo AreaB AreaDelta LinB : ℝ)
    (hμ : 0<μ) (hA : 0≤A) (hF : 0≤F)
    (hStep : 0≤Step) (hRef : 0≤RefB) (hRem : 0≤Rem) (hGeo : 0≤Geo)
    (hArea : 0≤AreaB) (hDel : 0≤AreaDelta) (hLin : 0≤LinB)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (primitive : ∀ n h i, let D := R.registry n; let X := D.indexedIncidence h
      actualCircuitWedgeGramMap X (finRotate _) (D.localHingeScale h) i (R.taylorFlatLengths n h)
        ∈compactWedgeClass C μ)
    (coeff : ∀ n h i k l, let D := R.registry n; let X := D.indexedIncidence h
      let a := D.localHingeScale h; let P := physicalAnchor D.A (D.ref h)
      ‖a*(X i).after.directionCoeffs (normalizedWedgeFrame P a (X i).ray
        (X (finRotate _ i)).ray k) l‖≤A) :
    ∃ δ : ℝ,0<δ ∧ ∃ K : ℝ,0≤K ∧ ∀ r≥0,∀ n,
      PhysicalCircuitTaylorInputs G z n t r δ Step RefB Rem Geo AreaB AreaDelta LinB → ∀ h,
      |2*φ (R.hingeSample z n h)*G.hingeArea n h t*G.hingeDefect n h t-
        2*φ (R.hingeSample z n h)*R.taylorFlatArea n h*
          (R.registry n).defect (G.taylorPerturbation t (R.hingeSample z n h)) h|≤
      (K*r^2)*((R.registry n).localHingeScale h)^4 := by
  obtain ⟨δ,hδ,allOrders⟩ := actual_circuit_uniform_physical_Gram_taylor_ball C μ A hμ hA
  obtain ⟨L,hL,HL⟩ := allOrders 1
  obtain ⟨J,hJ,HJ⟩ := allOrders 2
  let K1 := (Ashape.maxStar:ℝ)*L
  let K2 := (Ashape.maxStar:ℝ)*J
  let Kθ := K2*Step^2/2+K1*Geo+K2*RefB*Rem
  let K := 2*F*(AreaB*Kθ+AreaDelta*LinB)
  have hK1 : 0≤K1 := by dsimp [K1]; positivity
  have hK2 : 0≤K2 := by dsimp [K2]; positivity
  have hKθ : 0≤Kθ := by dsimp [Kθ]; positivity
  refine ⟨δ,hδ,K,by dsimp [K]; positivity,?_⟩
  intro r hr n B
  let err (h : H n) := 2*φ (R.hingeSample z n h)*(G.hingeArea n h t*G.hingeDefect n h t)-
    2*φ (R.hingeSample z n h)*(R.taylorFlatArea n h*(R.registry n).defect
      (G.taylorPerturbation t (R.hingeSample z n h)) h)
  have hlocal (h : H n) : |err h|≤(K*r^2)*((R.registry n).localHingeScale h)^4 := by
    let c := R.hingeSample z n h
    let D := R.registry n
    let a := D.localHingeScale h
    let X := D.indexedIncidence h
    let next := finRotate (D.walk h).length
    let U := actualCircuitPhysicalGramDomain X next a
    let flat := R.taylorFlatLengths n h
    let base := G.taylorFrozenLengths n h t c
    let f := G.taylorCircuit n h
    let aff := G.taylorAffineTerm n h t c
    let rem := G.taylorMetricTail n h t c
    let geo := G.taylorPathError n h t c
    let d := aff+rem+geo
    let Kball := closedBall flat δ
    have ha : 0<a := D.localHingeScale_pos h
    have H₁ x (hx : x∈Kball) := HL X next (G.pos n h) a ha.ne' flat (primitive n h) (coeff n h) x hx
    have H₂ x (hx : x∈Kball) := HJ X next (G.pos n h) a ha.ne' flat (primitive n h) (coeff n h) x hx
    have hcard : (Fintype.card (Fin (D.walk h).length):ℝ)≤(Ashape.maxStar:ℝ) := by
      rw [Fintype.card_fin]
      exact_mod_cast Ashape.star_bound n h
    have hU : IsOpen U := actualCircuitPhysicalGramDomain_isOpen X next a
    have hKU : Kball⊆U := fun _ hx => (H₁ _ hx).1
    have hf : ContDiffOn ℝ 2 f U :=
      actualNormalizedLengthDefect_contDiffOn_physicalGram X next (G.pos n h) a ha.ne' 2
    have eD : d=G.taylorActualLengths n h t-base := by
      dsimp [d,geo,PhysicalGeodesicHistory.taylorPathError,base,aff,rem]
      abel
    have hfit : RefB*r^2+Step*a*r≤δ := B.fit h
    have hbase : base∈Kball := mem_closedBall.2 (by
      rw [dist_eq_norm]
      exact (B.frozen_near h).trans (by dsimp [a,D] at hfit ⊢; nlinarith [mul_nonneg (mul_nonneg hStep (D.localHingeScale_pos h).le) hr]))
    have hseg : ∀ v∈Icc (0:ℝ) 1,base+v • d∈Kball := by
      intro v hv
      apply mem_closedBall.2
      rw [dist_eq_norm,show base+v • d-flat=(base-flat)+v • d by abel]
      have hdir : ‖v • d‖≤Step*a*r := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hv.2).trans (by rw [eD]; exact B.length_inc h)
      exact ((norm_add_le _ _).trans (add_le_add (B.frozen_near h) hdir)).trans hfit
    have hFirst : ‖fderiv ℝ f base‖≤K1 := by
      rw [←norm_iteratedFDeriv_one]
      exact (H₁ _ hbase).2.trans (mul_le_mul_of_nonneg_right hcard hL)
    have hSecond : ∀ x∈Kball, ‖iteratedFDeriv ℝ 2 f x‖≤K2 :=
      fun x hx => (H₂ x hx).2.trans (mul_le_mul_of_nonneg_right hcard hJ)
    have hθ := strict_branch_nonlinear_defect_error f U Kball hU (convex_closedBall _ _)
      hKU hf base flat aff rem geo hbase (mem_closedBall_self hδ.le) (B.frozen_zero h)
      a r K2 Step RefB Rem Geo ha.le hr hK2 hStep hRef hRem hGeo hSecond hseg
      (by rw [show aff+rem+geo=d from rfl,eD]; exact B.length_inc h)
      (B.frozen_near h) (B.metric_tail h) (B.path_error h)
      ⟨B.affine_cancel_frozen h,B.affine_cancel_flat h⟩
    have hAct : base+(aff+rem+geo)=G.taylorActualLengths n h t := by
      change base+d=_
      rw [eD]
      abel
    have hErr : |G.hingeDefect n h t-D.defect (G.taylorPerturbation t c) h|≤Kθ*a^2*r^2 := by
      have hA' : f (G.taylorActualLengths n h t)=G.hingeDefect n h t := G.taylorCircuit_actual n h t
      have hL' : (fderiv ℝ f flat) (aff+rem)=D.defect (G.taylorPerturbation t c) h :=
        G.taylorCircuit_linear_actual n h t c (B.determinant h)
      rw [hAct,hA',hL'] at hθ
      exact hθ.trans (by dsimp only [Kθ]; gcongr)
    have hw := weighted_hinge_error (G.hingeArea n h t) (R.taylorFlatArea n h)
      (G.hingeDefect n h t) (D.defect (G.taylorPerturbation t c) h) (φ c) a r Kθ AreaDelta AreaB LinB F
      ⟨ha.le,hr,hKθ,hDel,hArea,hLin,hF⟩ (B.area_bound h) (B.area_delta h) hErr
      (B.linear_bound h) (testBound n h)
    exact hw.trans_eq (by dsimp [K,a,D]; ring)
  intro h
  convert hlocal h using 1
  unfold err
  congr 1
  ring

theorem physical_geodesic_pointwise_weighted_taylor_from_actual_cancellations
    (Ashape : UniformCausalShape R) (G : PhysicalGeodesicHistory R)
    (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) (t Cshape F Step RefB Rem Geo AreaB AreaDelta LinB : ℝ)
    (hCshape : 0<Cshape) (hF : 0≤F) (hStep : 0≤Step) (hRef : 0≤RefB)
    (hRem : 0≤Rem) (hGeo : 0≤Geo) (hArea : 0≤AreaB) (hDel : 0≤AreaDelta) (hLin : 0≤LinB)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤Cshape)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (hg : Differentiable ℝ (fun x=>G.g (t,x))) :
    ∃ ε>0,∃ δ>0,∃ K≥0,∀ r≥0,∀ n,
      (∀ h,‖G.g (t,R.hingeSample z n h)-flatPairContinuous‖≤ε) →
      PhysicalCircuitSizeInputs G z n t r δ Step RefB Rem Geo AreaB AreaDelta LinB →
      ∀ h, |2*φ (R.hingeSample z n h)*G.hingeArea n h t*G.hingeDefect n h t-
        2*φ (R.hingeSample z n h)*R.taylorFlatArea n h*
          (R.registry n).defect (G.taylorPerturbation t (R.hingeSample z n h)) h|≤
      (K*r^2)*((R.registry n).localHingeScale h)^4 := by
  obtain ⟨ε,hε,B⟩ := Ashape.uniform_actual_frozen_admissibility G Cshape hCshape shape
  obtain ⟨e,he,C⟩ := physical_frozen_metric_nondeg_near_flat
  obtain ⟨Cg,μ,Ab,hμ,hAb,hBase,hCoef⟩ := Ashape.uniform_flat_primitive_wedges G Cshape hCshape shape
  obtain ⟨δ,hδ,K,hK,W⟩ := physical_geodesic_pointwise_weighted_taylor_from_primitive_margins Ashape G z φ
    t Cg μ Ab F Step RefB Rem Geo AreaB AreaDelta LinB hμ hAb hF hStep hRef hRem hGeo hArea hDel hLin
    testBound hBase hCoef
  refine ⟨min ε e,lt_min hε he,δ,hδ,K,hK,fun r hr n near V=>W r hr n ?_⟩
  have b (h : H n) := B n h t (R.hingeSample z n h) ((near h).trans (min_le_left ε e))
  refine ⟨fun h=>G.taylorFrozen_defect_zero n h t _ (b h),V.fit,V.frozen_near,V.length_inc,
    V.metric_tail,V.path_error,fun h=>G.taylorCircuit_affine_zero_at_flat n h t _ (hg _),
    fun h=>G.taylorCircuit_affine_zero_at_actual_frozen n h t _ (hg _)
      (C _ ((near h).trans (min_le_right ε e))) (b h),?_,V.area_bound,V.area_delta,V.linear_bound⟩
  intro h
  let P := physicalAnchor (R.registry n).A ((R.registry n).ref h)
  let x := P.triangle.tangent (refAxis 0)
  let y := P.triangle.tangent (refAxis 1)
  have A : P.triangle.gram.det=flatPair x x*flatPair y y-(flatPair x y)^2 := by
    rw [Matrix.det_fin_two]
    simp only [ProperParam.gram_apply,←flatPair_apply,x,y]
    rw [flatPair_comm (P.triangle.tangent (refAxis 1)) (P.triangle.tangent (refAxis 0)),pow_two]
  change flatPair x x*flatPair y y-(flatPair x y)^2≠0
  rw [←A]
  exact ((R.registry n).anchorTriangle_gram_pos h).ne'

#print axioms physical_geodesic_pointwise_weighted_taylor_from_primitive_margins
#print axioms physical_geodesic_pointwise_weighted_taylor_from_actual_cancellations
end
end SAQG.Sections.Gravity.ReggeInterpolation
