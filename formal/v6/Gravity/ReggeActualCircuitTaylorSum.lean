import Gravity.ReggePhysicalCircuitUniformTaylor
import Gravity.ReggeAdaptiveVariation
import Gravity.NonlinearLengthRay
import Gravity.ReggeNormalizedDerivative

/-! The original shape-weighted nonlinear Taylor sum for the actual
geodesic action, with actual finite circuit derivative bounds. The
independent short-edge, same-chart linear comparison, area and affine
identities remain hypotheses; the local or summed nonlinear remainders
are not hypotheses. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Metric Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 1300000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

abbrev HingeCircuitData (R : PhysicalFiniteRefinement Q T E H) (n : ℕ) (h : H n) :=
  Fin ((R.registry n).walk h).length → EdgeData

def PhysicalGeodesicHistory.taylorCircuit (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) : HingeCircuitData R n h → ℝ :=
  actualNormalizedLengthDefect ((R.registry n).indexedIncidence h) (finRotate _)
    (G.pos n h) ((R.registry n).localHingeScale h)

def PhysicalFiniteRefinement.taylorFlatLengths (R : PhysicalFiniteRefinement Q T E H)
    (n : ℕ) (h : H n) : HingeCircuitData R n h :=
  flatNormalizedCircuitData ((R.registry n).indexedIncidence h) ((R.registry n).localHingeScale h)

def PhysicalGeodesicHistory.taylorActualLengths (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (t : ℝ) : HingeCircuitData R n h :=
  fun i => (((R.registry n).localHingeScale h)^2)⁻¹ • G.squaredEdges n (R.incidentCell n h i) t

def PhysicalGeodesicHistory.taylorFrozenLengths (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (t : ℝ) (c : Coord) : HingeCircuitData R n h :=
  fun i j k =>
    let e := ((R.registry n).indexedIncidence h i).after.vertex k-
      ((R.registry n).indexedIncidence h i).after.vertex j
    (((R.registry n).localHingeScale h)^2)⁻¹ * G.g (t,c) e e

def PhysicalFiniteRefinement.taylorFlatArea (R : PhysicalFiniteRefinement Q T E H)
    (n : ℕ) (h : H n) : ℝ :=
  (physicalAnchor (R.registry n).A ((R.registry n).ref h)).triangle.properArea

def PhysicalGeodesicHistory.taylorPerturbation (G : PhysicalGeodesicHistory R)
    (t : ℝ) (c : Coord) : Coord→EdgeMetric Coord :=
  fun x => G.g (t,x)-G.g (t,c)

def PhysicalGeodesicHistory.taylorAffineTerm (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (t : ℝ) (c : Coord) : HingeCircuitData R n h :=
  normalizedPhysicalMomentDirection ((R.registry n).indexedIncidence h)
    ((R.registry n).localHingeScale h) (fun x => (fderiv ℝ (fun y => G.g (t,y)) c) (x-c))

def PhysicalGeodesicHistory.taylorMetricTail (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (t : ℝ) (c : Coord) : HingeCircuitData R n h :=
  normalizedPhysicalMomentDirection ((R.registry n).indexedIncidence h)
    ((R.registry n).localHingeScale h) (G.taylorPerturbation t c) - G.taylorAffineTerm n h t c

def PhysicalGeodesicHistory.taylorPathError (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (t : ℝ) (c : Coord) : HingeCircuitData R n h :=
  G.taylorActualLengths n h t -
    (G.taylorFrozenLengths n h t c + (G.taylorAffineTerm n h t c+G.taylorMetricTail n h t c))

theorem PhysicalGeodesicHistory.taylorCircuit_actual (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (t : ℝ) :
    G.taylorCircuit n h (G.taylorActualLengths n h t)=G.hingeDefect n h t := by
  unfold PhysicalGeodesicHistory.taylorCircuit PhysicalGeodesicHistory.hingeDefect
  unfold actualNormalizedLengthDefect
  dsimp only [PhysicalGeodesicHistory.taylorActualLengths]
  simp only [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ((R.registry n).localHingeScale_pos h).ne'),one_smul]

theorem PhysicalGeodesicHistory.taylorCircuit_linear_actual (G : PhysicalGeodesicHistory R)
    (n : ℕ) (h : H n) (t : ℝ) (c : Coord)
    (hdet : let P := physicalAnchor (R.registry n).A ((R.registry n).ref h)
      let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1)
      flatPair x x*flatPair y y-(flatPair x y)^2≠0) :
    fderiv ℝ (G.taylorCircuit n h) (R.taylorFlatLengths n h)
      (G.taylorAffineTerm n h t c+G.taylorMetricTail n h t c) =
      (R.registry n).defect (G.taylorPerturbation t c) h := by
  unfold PhysicalGeodesicHistory.taylorMetricTail
  rw [←add_sub_assoc,add_sub_cancel_left,PhysicalGeodesicHistory.taylorCircuit,PhysicalFiniteRefinement.taylorFlatLengths]
  rw [actualNormalizedLengthDefect_fderiv_moments _ _ _ _ ((R.registry n).localHingeScale_pos h).ne'
    (G.taylorPerturbation t c) ((R.registry n).indexedIncidence_matches h)
    (G.orientation_registered n h) hdet, (R.registry n).defect_indexed]

structure PhysicalCircuitTaylorInputs (G : PhysicalGeodesicHistory R)
    (z : ∀ n,H n→Ref 2) (n : ℕ) (t r δ Step RefB Rem Geo AreaB AreaDelta LinB : ℝ) : Prop where
  frozen_zero : ∀ h, G.taylorCircuit n h (G.taylorFrozenLengths n h t (R.hingeSample z n h))=0
  fit : ∀ h, RefB*r^2+Step*(R.registry n).localHingeScale h*r≤δ
  frozen_near : ∀ h, ‖G.taylorFrozenLengths n h t (R.hingeSample z n h)-R.taylorFlatLengths n h‖≤RefB*r^2
  length_inc : ∀ h, ‖G.taylorActualLengths n h t-G.taylorFrozenLengths n h t (R.hingeSample z n h)‖≤
    Step*(R.registry n).localHingeScale h*r
  metric_tail : ∀ h, ‖G.taylorMetricTail n h t (R.hingeSample z n h)‖≤Rem*((R.registry n).localHingeScale h)^2
  path_error : ∀ h, ‖G.taylorPathError n h t (R.hingeSample z n h)‖≤Geo*((R.registry n).localHingeScale h)^2*r^2
  affine_cancel_flat : ∀ h,
    fderiv ℝ (G.taylorCircuit n h) (R.taylorFlatLengths n h) (G.taylorAffineTerm n h t (R.hingeSample z n h))=0
  affine_cancel_frozen : ∀ h,
    fderiv ℝ (G.taylorCircuit n h) (G.taylorFrozenLengths n h t (R.hingeSample z n h))
      (G.taylorAffineTerm n h t (R.hingeSample z n h))=0
  determinant : ∀ h, let P := physicalAnchor (R.registry n).A ((R.registry n).ref h)
    let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1)
    flatPair x x*flatPair y y-(flatPair x y)^2≠0
  area_bound : ∀ h, |G.hingeArea n h t|≤AreaB*((R.registry n).localHingeScale h)^2
  area_delta : ∀ h, |G.hingeArea n h t-R.taylorFlatArea n h|≤AreaDelta*((R.registry n).localHingeScale h)^2*r^2
  linear_bound : ∀ h, |(R.registry n).defect (G.taylorPerturbation t (R.hingeSample z n h)) h|≤
    LinB*((R.registry n).localHingeScale h)^2

theorem physical_geodesic_weighted_taylor_sum_from_primitive_margins
    [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (H n)]
    (Ashape : UniformCausalShape R) (G : PhysicalGeodesicHistory R)
    (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) (t Cshape C μ A F Step RefB Rem Geo AreaB AreaDelta LinB : ℝ)
    (hCshape : 0≤Cshape) (hμ : 0<μ) (hA : 0≤A) (hF : 0≤F)
    (hStep : 0≤Step) (hRef : 0≤RefB) (hRem : 0≤Rem) (hGeo : 0≤Geo)
    (hArea : 0≤AreaB) (hDel : 0≤AreaDelta) (hLin : 0≤LinB)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤Cshape)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (primitive : ∀ n h i, let D := R.registry n; let X := D.indexedIncidence h
      actualCircuitWedgeGramMap X (finRotate _) (D.localHingeScale h) i (R.taylorFlatLengths n h)
        ∈compactWedgeClass C μ)
    (coeff : ∀ n h i k l, let D := R.registry n; let X := D.indexedIncidence h
      let a := D.localHingeScale h; let P := physicalAnchor D.A (D.ref h)
      ‖a*(X i).after.directionCoeffs (normalizedWedgeFrame P a (X i).ray
        (X (finRotate _ i)).ray k) l‖≤A) :
    ∃ δ : ℝ,0<δ ∧ ∃ K : ℝ,0≤K ∧ ∀ r≥0,∀ n,
      PhysicalCircuitTaylorInputs G z n t r δ Step RefB Rem Geo AreaB AreaDelta LinB →
      |G.sampledAction φ z n t-
        ∑ h : H n,2*φ (R.hingeSample z n h)*R.taylorFlatArea n h*
          (R.registry n).defect (G.taylorPerturbation t (R.hingeSample z n h)) h|≤
      (K*r^2)*(physicalAdaptiveCountConstant Cshape*(volume : Measure Coord).real (R.domain n)) := by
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
  have hsum := physical_registered_adaptive_weighted_error (R.registry n) (R.face n)
    (R.interiors_disjoint n) Cshape K r hCshape (by dsimp [K]; positivity) (shape n) err hlocal
  have he : G.sampledAction φ z n t-
      ∑ h : H n,2*φ (R.hingeSample z n h)*R.taylorFlatArea n h*
        (R.registry n).defect (G.taylorPerturbation t (R.hingeSample z n h)) h =
      ∑ h : H n,err h := by
    unfold PhysicalGeodesicHistory.sampledAction
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    dsimp [err]
    ring
  rw [he]
  exact hsum

#print axioms PhysicalGeodesicHistory.taylorCircuit_actual
#print axioms PhysicalGeodesicHistory.taylorCircuit_linear_actual
#print axioms physical_geodesic_weighted_taylor_sum_from_primitive_margins
end
end SAQG.Sections.Gravity.ReggeInterpolation
