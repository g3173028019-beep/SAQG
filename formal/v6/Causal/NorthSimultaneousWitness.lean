import Causal.PlaneAlignedFacet
import Mathlib.Tactic.Abel

/-! Simultaneous native realization of all three actual north tent cells.
The outward marking is taken from the radial shell facet, its physical
future side comes from the reference transverse tilt, and the parity gauge
is fixed once by the measured cross signs. One signed radius per overlap is
then forced by registered length data, not chosen as a new variable. -/
namespace SAQG.Causal.FacetTransport
open FixedFacet Matrix
open scoped Matrix Topology
noncomputable section

def transportedPlaneParity (k : Fin 3) : ℝ := referencePlaneParity k
theorem transported_parity_sq (k : Fin 3) : (transportedPlaneParity k)^2=1 := reference_parity_square k

def referenceFutureSide (k : Fin 3) : Bool := if k=1 then false else true

def referencePlanarEquator (i : Fin 3) : ℚ×ℚ :=
  if i=0 then (1,0) else if i=1 then (0,1) else (-1,-1)

def shellLineReading (v r : ℚ×ℚ) : ℚ := v.1*r.2-v.2*r.1

/-- The off-facet time side is fixed at the explicit tilted shell
reference. The tests use one marked outward shell conormal, evaluated on
the source dual tilt and the actual other shell point. Flipping the
covector would flip both factors, not the physical time side. -/
theorem reference_future_side_from_shell_marking (k : Fin 3) :
    referenceFutureSide k=true ↔
    0 < shellLineReading (referencePlanarEquator (k+2)) (8/3,10/3) *
      shellLineReading (referencePlanarEquator (k+2)) (referencePlanarEquator (k+1)) := by
  fin_cases k <;> norm_num [referenceFutureSide,referencePlanarEquator,shellLineReading]

theorem referenceLength_symm (d : NorthLengthVariation) (i j : TentVertex) :
    referenceVaried d i j=referenceVaried d j i := by
  have e : referenceSquared ℚ i j = referenceSquared ℚ j i := by
    unfold referenceSquared referenceMetric obliqueEuclidean referenceTiltForm
    dsimp only
    ring
  unfold referenceVaried
  rw [e]
  congr 1
  cases i <;> cases j <;> rfl

theorem referenceLength_diag (d : NorthLengthVariation) (i : TentVertex) :
    referenceVaried d i i=0 := by
  cases i <;>
    simp [referenceVaried,northLengthChange,referenceSquared,referenceMetric,obliqueEuclidean,
      referenceTiltForm]

def ringGram (d : NorthLengthVariation) (k : Fin 3) : LorentzGram :=
  referenceNorthChart d k false

def flipLast (e : ℝ) (v : ℝ×ℝ×ℝ×ℝ) : ℝ×ℝ×ℝ×ℝ := (v.1,v.2.1,v.2.2.1,e*v.2.2.2)

theorem vectorized_flip_preserves_sq (s : ℝ) (hs : s^2=1) (u v : ℝ×ℝ×ℝ×ℝ) :
    lor (fromTuple (flipLast s u)-fromTuple (flipLast s v))
      (fromTuple (flipLast s u)-fromTuple (flipLast s v)) =
    lorentzDot4 (displacement u v) (displacement u v) := by
  rw [vectorized_displacement,lor_from_tuple]
  simp only [flipLast,displacement,lorentzDot4]
  linear_combination (u.2.2.2-v.2.2.2)^2*hs

def nativeNorthTuple (d : NorthLengthVariation) (k : Fin 3) (i : Fin 5) :
    ℝ×ℝ×ℝ×ℝ :=
  Fin.cases (0,0,0,0) ((ringGram d k).markedSpoke (referenceFutureSide k)) i

theorem nativeNorthTuple_zero (d : NorthLengthVariation) (k : Fin 3) :
    nativeNorthTuple d k 0=(0,0,0,0) := rfl

theorem nativeNorthTuple_succ (d : NorthLengthVariation) (k : Fin 3) (i : Fin 4) :
    nativeNorthTuple d k i.succ=(ringGram d k).markedSpoke (referenceFutureSide k) i := by
  simp only [nativeNorthTuple,Fin.cases_succ]

def ringCellPoint (d : NorthLengthVariation) (k : Fin 3) (i : Fin 5) : V4 :=
  fromTuple (flipLast (transportedPlaneParity k) (nativeNorthTuple d k i))

theorem ringCellPoint_lengths (d : NorthLengthVariation) (k : Fin 3)
    (h : (ringGram d k).Strict) (i j : Fin 5) :
    lor (ringCellPoint d k i-ringCellPoint d k j) (ringCellPoint d k i-ringCellPoint d k j) =
      northMarkedLengths (referenceVaried d) k false i j := by
  let table := northMarkedLengths (referenceVaried d) k false
  have sym (a b : Fin 5) : table a b=table b a := referenceLength_symm _ _ _
  have diag (a : Fin 5) : table a a=0 := referenceLength_diag _ _
  have rg : ringGram d k = LorentzGram.fromSquaredEdges table := rfl
  have strict : (LorentzGram.fromSquaredEdges table).Strict := h
  unfold ringCellPoint
  rw [vectorized_flip_preserves_sq (transportedPlaneParity k) (transported_parity_sq k)]
  change lorentzDot4 (displacement (nativeNorthTuple d k i) (nativeNorthTuple d k j))
    (displacement (nativeNorthTuple d k i) (nativeNorthTuple d k j))=table i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [nativeNorthTuple_zero,displacement,lorentzDot4,diag]
    | succ j =>
      simp only [nativeNorthTuple_zero,nativeNorthTuple_succ,lorentz_displacement_gram]
      change lorentzDot4 (0,0,0,0) (0,0,0,0) + lorentzDot4 _ _ -
        2*lorentzDot4 (0,0,0,0) _ = table 0 j.succ
      have z (v : ℝ×ℝ×ℝ×ℝ) : lorentzDot4 (0,0,0,0) v=0 := by simp [lorentzDot4]
      rw [z,z,zero_add,mul_zero,sub_zero]
      exact squared_edges_realize_spoke_lengths table (referenceFutureSide k) sym diag strict j
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      simp only [nativeNorthTuple_zero,nativeNorthTuple_succ,lorentz_displacement_gram]
      have z (v : ℝ×ℝ×ℝ×ℝ) : lorentzDot4 v (0,0,0,0)=0 := by simp [lorentzDot4]
      rw [z,z,add_zero,mul_zero,sub_zero,sym]
      exact squared_edges_realize_spoke_lengths table (referenceFutureSide k) sym diag strict i
    | succ j =>
      simpa only [nativeNorthTuple_succ,rg] using
        squared_edges_realize_remaining_lengths table (referenceFutureSide k) sym diag strict i j

/-- Outgoing mark order and incoming mark order differ by exactly the two
last slots. The off-facet vertex is not identified with its neighbor. -/
def incomingSwap : Fin 5→Fin 5 := Equiv.swap 3 4

theorem incomingCellMark (k : Fin 3) (i : Fin 5) :
    northSharedMark k true i=northSharedMark (nextNorth k) false (incomingSwap i) := by
  revert k i
  decide

def northNativeVertex (d : NorthLengthVariation) (k : Fin 3) (v : TentVertex) : V4 :=
  if v=.old then ringCellPoint d k 0 else if v=.new then ringCellPoint d k 1 else
  if v=.shell .U then ringCellPoint d k 2 else
  if v=.shell (northEquator (k+2)) then ringCellPoint d k 3 else ringCellPoint d k 4

theorem northNativeVertex_outmark (d : NorthLengthVariation) (k : Fin 3) (i : Fin 5) :
    northNativeVertex d k (northSharedMark k false i)=ringCellPoint d k i := by
  fin_cases k <;> fin_cases i <;> simp [northNativeVertex,northSharedMark,northEquator]

abbrev NativeBranchAt (d : NorthLengthVariation) : Prop :=
  ∀ k : Fin 3, (∀ side, (referenceNorthChart d k side).Strict) ∧
    (∀ side, let G := referenceNorthChart d k false
      0<G.spatial.f ∧ 0<G.w^2-(G.time side)^2 ∧
        0<G.w*(referencePlaneParity k : ℝ)*(referencePlaneParity (k+2) : ℝ))

def outRadius (d : NorthLengthVariation) (k : Fin 3) : ℝ :=
  transportedPlaneParity k*(ringGram d k).spatial.f
def inTime (d : NorthLengthVariation) (k : Fin 3) : ℝ :=
  (ringGram d k).time (referenceFutureSide k)
def inZ (d : NorthLengthVariation) (k : Fin 3) : ℝ :=
  transportedPlaneParity k*(ringGram d k).w
def inBeta (d : NorthLengthVariation) (k : Fin 3) : ℝ := measuredBeta (inTime d k) (inZ d k)
def inRadius (d : NorthLengthVariation) (k : Fin 3) : ℝ :=
  axialSign (inZ d k)*rayRadius (inTime d k) (inZ d k)

theorem native_incoming_margin (d : NorthLengthVariation) (h : NativeBranchAt d) (k : Fin 3) :
    0<(inZ d k)^2-(inTime d k)^2 := by
  unfold inZ inTime
  rw [mul_pow,transported_parity_sq k,one_mul]
  exact ((h k).2 (referenceFutureSide k)).2.1

theorem transported_parity_nonzero (k : Fin 3) : transportedPlaneParity k≠0 := by
  intro h
  have hh := reference_parity_square k
  change (transportedPlaneParity k)^2=1 at hh
  simp [h] at hh

theorem inRadius_nonzero (d : NorthLengthVariation) (h : NativeBranchAt d) (k : Fin 3) :
    inRadius d k ≠ 0 := by
  have plus : 0<rayRadius (inTime d k) (inZ d k) := Real.sqrt_pos.2 (native_incoming_margin d h k)
  have hsg : axialSign (inZ d k)≠0 := by unfold axialSign; split <;> norm_num
  exact mul_ne_zero hsg plus.ne'

theorem incoming_coords (d : NorthLengthVariation) (h : NativeBranchAt d) (k : Fin 3) :
    inRadius d k*Real.sinh (inBeta d k)=inTime d k ∧
      inRadius d k*Real.cosh (inBeta d k)=inZ d k := by
  have e := measuredSpacelikeRay_exact (inTime d k) (inZ d k) (native_incoming_margin d h k)
  exact ⟨(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩

def outFaceData (d : NorthLengthVariation) (h : NativeBranchAt d) (k : Fin 3) : PlaneFacetData :=
  let G := ringGram d k
  let hc := G.spatial.pivot_roots_positive ((h k).1 false).facet
  ⟨G.spatial.a,G.spatial.b,G.spatial.c,G.spatial.d,G.spatial.e,outRadius d k,0,
    hc.1,hc.2.1,mul_ne_zero (transported_parity_nonzero k) hc.2.2.ne'⟩

def inFaceData (d : NorthLengthVariation) (h : NativeBranchAt d) (k : Fin 3) : PlaneFacetData :=
  let G := ringGram d k
  let hc := G.spatial.pivot_roots_positive ((h k).1 false).facet
  ⟨G.spatial.a,G.spatial.b,G.spatial.c,G.u,G.v,inRadius d k,inBeta d k,
    hc.1,hc.2.1,inRadius_nonzero d h k⟩

theorem zero_from_tuple : fromTuple (0,0,0,0)=(0:V4) := by
  funext i
  fin_cases i <;> rfl

theorem ring_cell_point_zero (d : NorthLengthVariation) (k : Fin 3) :
    ringCellPoint d k 0=0 := by
  unfold ringCellPoint
  rw [nativeNorthTuple_zero]
  simp only [flipLast,mul_zero,zero_from_tuple]

theorem ring_cell_point_one (d : NorthLengthVariation) (k : Fin 3) :
    ringCellPoint d k 1=fromTuple (0,(ringGram d k).spatial.a,0,0) := by
  change ringCellPoint d k (0:Fin 4).succ=_
  unfold ringCellPoint
  rw [nativeNorthTuple_succ]
  simp [LorentzGram.markedSpoke,LorentzGram.spoke0,liftSpacelike,SpatialGram.spoke0,flipLast]

theorem ring_cell_point_two (d : NorthLengthVariation) (k : Fin 3) :
    ringCellPoint d k 2=fromTuple (0,(ringGram d k).spatial.b,(ringGram d k).spatial.c,0) := by
  change ringCellPoint d k (1:Fin 4).succ=_
  unfold ringCellPoint
  rw [nativeNorthTuple_succ]
  simp [LorentzGram.markedSpoke,LorentzGram.spoke1,liftSpacelike,SpatialGram.spoke1,flipLast]

theorem ring_cell_point_three (d : NorthLengthVariation) (k : Fin 3) :
    ringCellPoint d k 3=fromTuple (0,(ringGram d k).spatial.d,(ringGram d k).spatial.e,outRadius d k) := by
  change ringCellPoint d k (2:Fin 4).succ=_
  unfold ringCellPoint
  rw [nativeNorthTuple_succ]
  simp [LorentzGram.markedSpoke,LorentzGram.spoke2,liftSpacelike,SpatialGram.spoke2,flipLast,outRadius]

theorem ring_cell_point_four (d : NorthLengthVariation) (k : Fin 3) :
    ringCellPoint d k 4=fromTuple (inTime d k,(ringGram d k).u,(ringGram d k).v,inZ d k) := by
  change ringCellPoint d k (3:Fin 4).succ=_
  unfold ringCellPoint
  rw [nativeNorthTuple_succ]
  simp [LorentzGram.markedSpoke,LorentzGram.spoke3,flipLast,inTime,inZ]

theorem outgoing_points_match_native (d : NorthLengthVariation) (h : NativeBranchAt d)
    (k : Fin 3) (i : Fin 4) :
    (outFaceData d h k).native.points i=ringCellPoint d k i.castSucc := by
  fin_cases i
  · change 0=ringCellPoint d k 0
    exact (ring_cell_point_zero d k).symm
  · change fromTuple (0,(ringGram d k).spatial.a,0,0)=ringCellPoint d k 1
    exact (ring_cell_point_one d k).symm
  · change fromTuple (0,(ringGram d k).spatial.b,(ringGram d k).spatial.c,0)=ringCellPoint d k 2
    exact (ring_cell_point_two d k).symm
  · change fromTuple ((outRadius d k)*Real.sinh 0,(ringGram d k).spatial.d,
      (ringGram d k).spatial.e,(outRadius d k)*Real.cosh 0)=ringCellPoint d k 3
    rw [Real.sinh_zero,Real.cosh_zero,mul_zero,mul_one,ring_cell_point_three]

theorem incoming_points_match_native (d : NorthLengthVariation) (h : NativeBranchAt d)
    (k : Fin 3) (i : Fin 4) :
    (inFaceData d h k).native.points i=ringCellPoint d k (incomingSwap i.castSucc) := by
  have e := incoming_coords d h k
  fin_cases i
  · change 0=ringCellPoint d k 0
    exact (ring_cell_point_zero d k).symm
  · change fromTuple (0,(ringGram d k).spatial.a,0,0)=ringCellPoint d k 1
    exact (ring_cell_point_one d k).symm
  · change fromTuple (0,(ringGram d k).spatial.b,(ringGram d k).spatial.c,0)=ringCellPoint d k 2
    exact (ring_cell_point_two d k).symm
  · change fromTuple ((inRadius d k)*Real.sinh (inBeta d k),(ringGram d k).u,
      (ringGram d k).v,(inRadius d k)*Real.cosh (inBeta d k))=ringCellPoint d k 4
    rw [e.1,e.2,ring_cell_point_four]

def nativeOutRegistration (d : NorthLengthVariation) (h : NativeBranchAt d) (k : Fin 3) :
    RegisteredFacet (northMarkedLengths (referenceVaried d) k false) where
  facet := (outFaceData d h k).native
  registered := by
    intro i j
    change lor ((outFaceData d h k).native.points i-(outFaceData d h k).native.points j)
      ((outFaceData d h k).native.points i-(outFaceData d h k).native.points j)=_
    rw [outgoing_points_match_native,outgoing_points_match_native]
    exact ringCellPoint_lengths d k ((h k).1 false) i.castSucc j.castSucc

def nativeInRegistration (d : NorthLengthVariation) (h : NativeBranchAt d) (k : Fin 3) :
    RegisteredFacet (northMarkedLengths (referenceVaried d) k true) where
  facet := (inFaceData d h (nextNorth k)).native
  registered := by
    intro i j
    change lor ((inFaceData d h (nextNorth k)).native.points i-(inFaceData d h (nextNorth k)).native.points j)
      ((inFaceData d h (nextNorth k)).native.points i-(inFaceData d h (nextNorth k)).native.points j)=_
    rw [incoming_points_match_native,incoming_points_match_native,
      ringCellPoint_lengths d (nextNorth k) ((h (nextNorth k)).1 false)]
    unfold northMarkedLengths
    rw [← incomingCellMark k i.castSucc,← incomingCellMark k j.castSucc]

theorem in_gauge_sign (d : NorthLengthVariation) (h : NativeBranchAt d) (k : Fin 3) :
    axialSign (inZ d k) = transportedPlaneParity (k+2) := by
  unfold inZ
  have H := ((h k).2 (referenceFutureSide k)).2.2
  change 0<(ringGram d k).w*transportedPlaneParity k*transportedPlaneParity (k+2) at H
  have O : axialSign (transportedPlaneParity k*(ringGram d k).w) =
      transportedPlaneParity (k+2)*1 :=
    axial_sign_units (reference_parity_square _) (by norm_num)
      (by simpa [mul_comm (transportedPlaneParity k),mul_one] using H)
  simpa only [mul_one] using O

theorem actual_cross_facet_radius_matches (d : NorthLengthVariation) (h : NativeBranchAt d) (k : Fin 3) :
    outRadius d k=inRadius d (nextNorth k) := by
  let A := nativeOutRegistration d h k
  let B := nativeInRegistration d h k
  have same i j := (A.registered i j).trans
    ((north_circuit_real_length_registration (referenceVaried d) k i j).trans (B.registered i j).symm)
  have e := transition_isometry A.facet B.facet same A.facet.hingeRay A.facet.hingeRay
  rw [registered_projected_ray_transports _ _ same] at e
  change lor (inFaceData d h (nextNorth k)).native.hingeRay (inFaceData d h (nextNorth k)).native.hingeRay =
    lor (outFaceData d h k).native.hingeRay (outFaceData d h k).native.hingeRay at e
  rw [(inFaceData d h (nextNorth k)).projected_ray_sq,(outFaceData d h k).projected_ray_sq] at e
  change (inRadius d (nextNorth k))^2=(outRadius d k)^2 at e
  have hk : (nextNorth k)+2=k := by fin_cases k <;> rfl
  have hsign : 0<outRadius d k*inRadius d (nextNorth k) := by
    unfold outRadius inRadius
    rw [in_gauge_sign d h,hk]
    have z : (transportedPlaneParity k* (ringGram d k).spatial.f)*
        (transportedPlaneParity k*rayRadius (inTime d (nextNorth k)) (inZ d (nextNorth k))) =
        (transportedPlaneParity k)^2*((ringGram d k).spatial.f *
          rayRadius (inTime d (nextNorth k)) (inZ d (nextNorth k))) := by ring
    rw [z,transported_parity_sq k,one_mul]
    exact mul_pos ((h k).2 (referenceFutureSide k)).1
      (Real.sqrt_pos.2 (native_incoming_margin d h _))
  have prod : (outRadius d k-inRadius d (nextNorth k))*(outRadius d k+inRadius d (nextNorth k))=0 := by
    nlinarith
  rcases mul_eq_zero.mp prod with he | he
  · exact sub_eq_zero.mp he
  · have s : inRadius d (nextNorth k)= -outRadius d k := by linarith
    rw [s] at hsign
    nlinarith [sq_nonneg (outRadius d k)]

def actualNativeRing (d : NorthLengthVariation) (h : NativeBranchAt d) :
    NorthRing (referenceVaried d) where
  localVertex := northNativeVertex d
  fromFacet := nativeOutRegistration d h
  intoFacet := nativeInRegistration d h
  orientation := by
    intro k
    change 0<(outFaceData d h k).native.frame.det *
      (inFaceData d h (nextNorth k)).native.frame.det
    rw [(outFaceData d h k).frame_determinant,(inFaceData d h (nextNorth k)).frame_determinant]
    change 0<((ringGram d k).spatial.a*(ringGram d k).spatial.c*outRadius d k)*
      ((ringGram d (nextNorth k)).spatial.a*(ringGram d (nextNorth k)).spatial.c*inRadius d (nextNorth k))
    rw [←actual_cross_facet_radius_matches d h k]
    obtain ⟨a,c,_⟩ := (ringGram d k).spatial.pivot_roots_positive ((h k).1 false).facet
    obtain ⟨b,e,_⟩ := (ringGram d (nextNorth k)).spatial.pivot_roots_positive ((h (nextNorth k)).1 false).facet
    have shift : ((ringGram d k).spatial.a*(ringGram d k).spatial.c*outRadius d k)*
        ((ringGram d (nextNorth k)).spatial.a*(ringGram d (nextNorth k)).spatial.c*outRadius d k) =
        ((ringGram d k).spatial.a*(ringGram d k).spatial.c*
          ((ringGram d (nextNorth k)).spatial.a*(ringGram d (nextNorth k)).spatial.c))*(outRadius d k)^2 := by ring
    rw [shift]
    exact mul_pos (mul_pos (mul_pos a c) (mul_pos b e)) (sq_pos_of_ne_zero (outFaceData d h k).ray_nonzero)
  registered_from := by
    intro k i
    change (outFaceData d h k).native.points i=_
    rw [outgoing_points_match_native,northNativeVertex_outmark]
  registered_into := by
    intro k i
    change (inFaceData d h (nextNorth k)).native.points i=_
    rw [incoming_points_match_native,incomingCellMark,northNativeVertex_outmark]

def actualMeasuredNativeRing (d : NorthLengthVariation) (h : NativeBranchAt d) :
    MeasuredNorthRing (actualNativeRing d h) where
  plane := fun _ => chartNormal
  betaIn := inBeta d
  betaOut := fun _ => 0
  scale := outRadius d
  scale_nonzero := fun k => (outFaceData d h k).ray_nonzero
  from_normal := fun _ => rfl
  into_normal := fun _ => rfl
  from_ray := fun k => (outFaceData d h k).actual_projected_ray
  into_ray := by
    intro k
    change (inFaceData d h (nextNorth k)).native.hingeRay=_
    rw [(inFaceData d h (nextNorth k)).actual_projected_ray]
    change inRadius d (nextNorth k) • chartNormal.put (unitS (inBeta d (nextNorth k))) =
      outRadius d k • chartNormal.put (unitS (inBeta d (nextNorth k)))
    rw [actual_cross_facet_radius_matches d h k]

/-- A simultaneous measured native witness on one genuine open set of
eleven independent global tent lengths, with the shell fixed and only the
stated source branch selected. All three faces are registered in shared
native cell coordinates. An exterior endpoint anchor is not used. -/
theorem actual_open_simultaneous_measured_north_ring :
    ∃ U : Set NorthLengthVariation, IsOpen U ∧ (0 : NorthLengthVariation)∈U ∧
      ∀ d∈U, ∃ R : NorthRing (referenceVaried d), Nonempty (MeasuredNorthRing R) := by
  obtain ⟨U,ho,h0,hU⟩ := reference_ring_measured_branch_common_open
  exact ⟨U,ho,h0,fun d hd => ⟨actualNativeRing d (hU d hd),⟨actualMeasuredNativeRing d (hU d hd)⟩⟩⟩


theorem actual_shell_tilt_dual (p : ℚ×ℚ×ℚ×ℚ) :
    obliqueEuclidean (100,8/3,10/3,3) p=referenceTiltForm p := by
  unfold obliqueEuclidean referenceTiltForm
  ring

/-- The verified scalar holonomy law now has a witness at every point of
the reference’s open independent-length neighborhood. -/
theorem measured_holonomy_on_actual_open_branch :
    ∃ U : Set NorthLengthVariation, IsOpen U ∧ (0 : NorthLengthVariation)∈U ∧
      ∀ d∈U, ∃ (R : NorthRing (referenceVaried d)) (M : MeasuredNorthRing R),
        ∀ p : ℝ×ℝ,
          R.holonomy (R.localVertex 0 .old+(M.plane 0).put p) =
            R.localVertex 0 .old+(M.plane 0).put (exactBoost (-M.defect) p) := by
  obtain ⟨U,ho,h0,hU⟩ := actual_open_simultaneous_measured_north_ring
  refine ⟨U,ho,h0,fun d hd => ?_⟩
  obtain ⟨R,⟨M⟩⟩ := hU d hd
  exact ⟨R,M,M.actual_holonomy_boost_is_minus_defect⟩

#print axioms measured_holonomy_on_actual_open_branch

#print axioms reference_future_side_from_shell_marking
#print axioms actual_cross_facet_radius_matches
#print axioms actual_open_simultaneous_measured_north_ring
end
end SAQG.Causal.FacetTransport

