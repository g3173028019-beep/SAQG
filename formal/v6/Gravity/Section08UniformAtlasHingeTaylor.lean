import Gravity.Section08ActualPointwiseHingeRemainder

/-! The physical per-hinge Taylor majorant is chosen once for the
common compact Gram/shape class, before the chart, radius, mesh,
registries, or smooth metric family are introduced. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory Metric AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 1650000

theorem actual_pointwise_hinge_Taylor_uniform_before_charts
    (Star : ℕ) (C μ A F Step RefB Rem Geo AreaB AreaDelta LinB : ℝ)
    (hμ : 0<μ) (hA : 0≤A) (hF : 0≤F)
    (hStep : 0≤Step) (hRef : 0≤RefB) (hRem : 0≤Rem) (hGeo : 0≤Geo)
    (hArea : 0≤AreaB) (hDel : 0≤AreaDelta) (hLin : 0≤LinB) :
    ∃ δ : ℝ,0<δ ∧ ∃ K : ℝ,0≤K ∧
    ∀ {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
      (G : PhysicalGeodesicHistory R)
      (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) (t : ℝ)
      (_hStar : ∀ n h,((R.registry n).walk h).length≤Star)
    (_testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (_primitive : ∀ n h i, let D := R.registry n; let X := D.indexedIncidence h
      actualCircuitWedgeGramMap X (finRotate _) (D.localHingeScale h) i (R.taylorFlatLengths n h)
        ∈compactWedgeClass C μ)
    (_coeff : ∀ n h i k l, let D := R.registry n; let X := D.indexedIncidence h
      let a := D.localHingeScale h; let P := physicalAnchor D.A (D.ref h)
      ‖a*(X i).after.directionCoeffs (normalizedWedgeFrame P a (X i).ray
        (X (finRotate _ i)).ray k) l‖≤A)
    ,∀ r≥0,∀ n,
      PhysicalCircuitTaylorInputs G z n t r δ Step RefB Rem Geo AreaB AreaDelta LinB → ∀ h,
      |2*φ (R.hingeSample z n h)*G.hingeArea n h t*G.hingeDefect n h t-
        2*φ (R.hingeSample z n h)*R.taylorFlatArea n h*
          (R.registry n).defect (G.taylorPerturbation t (R.hingeSample z n h)) h|≤
      (K*r^2)*((R.registry n).localHingeScale h)^4 := by
  obtain ⟨δ,hδ,allOrders⟩ := actual_circuit_uniform_physical_Gram_taylor_ball C μ A hμ hA
  obtain ⟨L,hL,HL⟩ := allOrders 1
  obtain ⟨J,hJ,HJ⟩ := allOrders 2
  let K1 := (Star:ℝ)*L
  let K2 := (Star:ℝ)*J
  let Kθ := K2*Step^2/2+K1*Geo+K2*RefB*Rem
  let K := 2*F*(AreaB*Kθ+AreaDelta*LinB)
  have hK1 : 0≤K1 := by dsimp [K1]; positivity
  have hK2 : 0≤K2 := by dsimp [K2]; positivity
  have hKθ : 0≤Kθ := by dsimp [Kθ]; positivity
  refine ⟨δ,hδ,K,by dsimp [K]; positivity,?_⟩
  intro Q T E H R G z φ t hStar testBound primitive coeff r hr n B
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
    have hcard : (Fintype.card (Fin (D.walk h).length):ℝ)≤(Star:ℝ) := by
      rw [Fintype.card_fin]
      exact_mod_cast hStar n h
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
#print axioms actual_pointwise_hinge_Taylor_uniform_before_charts
end
end SAQG.Sections.Gravity.ReggeInterpolation
