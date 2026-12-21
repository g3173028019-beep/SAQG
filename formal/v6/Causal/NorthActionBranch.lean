import Causal.NorthSimultaneousWitness
import Causal.CanonicalBoundaryTurn
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! §12.2–12.3: the actual three north simplex turns in the signed length
action are the turns already measured by native facet transport.  The
identification is on the reference's open eleven-length neighborhood.
The closed north hinge is not the entire Regge action. -/
namespace SAQG.Causal.FacetTransport
open FixedFacet Filter
open scoped Topology BigOperators
noncomputable section

def nativeProjection (v : V4) : ℝ×ℝ := (v 0,v 3)

theorem lor_of_coords (x y : V4) :
    lor x y = lorentzDot (nativeProjection x) (nativeProjection y) + x 1*y 1+x 2*y 2 := by
  simp only [lor,eta4,Matrix.mulVec_diagonal,dotProduct,Fin.sum_univ_four,
    nativeProjection,lorentzDot]
  norm_num
  ring


def markedApex (d : NorthLengthVariation) (k : Fin 3) (i j : Fin 5) : ℝ :=
  let sq := northMarkedLengths (referenceVaried d) k false
  (sq 0 i+sq 0 j-sq i j)/2

theorem marked_apex_is_realized (d : NorthLengthVariation) (k : Fin 3)
    (h : NativeBranchAt d) (i j : Fin 5) :
    markedApex d k i j=lor (ringCellPoint d k i) (ringCellPoint d k j) := by
  change (northMarkedLengths (referenceVaried d) k false 0 i+
    northMarkedLengths (referenceVaried d) k false 0 j-
    northMarkedLengths (referenceVaried d) k false i j)/2=_
  rw [← ringCellPoint_lengths d k ((h k).1 false) 0 i,
    ← ringCellPoint_lengths d k ((h k).1 false) 0 j,
    ← ringCellPoint_lengths d k ((h k).1 false) i j,
    ring_cell_point_zero,zero_sub,zero_sub,lor_sub_norm,lor_of_coords (-ringCellPoint d k i),
    lor_of_coords (-ringCellPoint d k j),lor_of_coords (ringCellPoint d k i) (ringCellPoint d k i),
    lor_of_coords (ringCellPoint d k j) (ringCellPoint d k j)]
  simp only [lorentzDot,nativeProjection,Pi.neg_apply]
  ring

def northHingeGram (d : NorthLengthVariation) : TentVertex→TentVertex→ℝ :=
  apexGram (referenceVaried d) .old

def northProjection (d : NorthLengthVariation) (r s : TentVertex) : ℝ :=
  coneProjection (northHingeGram d) .new (.shell .U) r s

def northHingeDet (d : NorthLengthVariation) : ℝ :=
  hingeGramDet (northHingeGram d) .new (.shell .U)

def northInLabel (k : Fin 3) : TentVertex := northSharedMark k false 4
def northOutLabel (k : Fin 3) : TentVertex := northSharedMark k false 3

theorem marked_apex_registered (d : NorthLengthVariation) (k : Fin 3) (i j : Fin 5) :
    markedApex d k i j =
      northHingeGram d (northSharedMark k false i) (northSharedMark k false j) := rfl

theorem projected_north_gram_actual (d : NorthLengthVariation) (h : NativeBranchAt d)
    (k : Fin 3) (r s : Fin 5) :
    northProjection d (northSharedMark k false r) (northSharedMark k false s) =
      lorentzDot (nativeProjection (ringCellPoint d k r)) (nativeProjection (ringCellPoint d k s)) := by
  have ap i j := (marked_apex_registered d k i j).symm.trans (marked_apex_is_realized d k h i j)
  have q := (ringGram d k).spatial.pivot_roots_positive ((h k).1 false).facet
  have g (i : Fin 5) : northHingeGram d .new (northSharedMark k false i) =
      lor (ringCellPoint d k 1) (ringCellPoint d k i) := ap 1 i
  have g' (i : Fin 5) : northHingeGram d (.shell .U) (northSharedMark k false i) =
      lor (ringCellPoint d k 2) (ringCellPoint d k i) := ap 2 i
  have r1 : northHingeGram d (northSharedMark k false r) .new =
      lor (ringCellPoint d k r) (ringCellPoint d k 1) := ap r 1
  have r2 : northHingeGram d (northSharedMark k false r) (.shell .U) =
      lor (ringCellPoint d k r) (ringCellPoint d k 2) := ap r 2
  have g11 : northHingeGram d .new .new = lor (ringCellPoint d k 1) (ringCellPoint d k 1) := ap 1 1
  have g12 : northHingeGram d .new (.shell .U) = lor (ringCellPoint d k 1) (ringCellPoint d k 2) := ap 1 2
  have g22 : northHingeGram d (.shell .U) (.shell .U) =
      lor (ringCellPoint d k 2) (ringCellPoint d k 2) := ap 2 2
  unfold northProjection coneProjection hingeGramDet
  rw [ap,g11,g12,g22,r1,r2,g s,g' s]
  rw [ring_cell_point_one,ring_cell_point_two]
  simp only [lor_of_coords]
  have p (a b c : ℝ) : nativeProjection (fromTuple (0,a,b,c))=(0,c) := rfl
  have p1 (a b c : ℝ) : fromTuple (0,a,b,c) 1=a := rfl
  have p2 (a b c : ℝ) : fromTuple (0,a,b,c) 2=b := rfl
  simp only [p,p1,p2,lorentzDot,neg_zero,zero_mul,mul_zero,zero_add,add_zero]
  ring_nf
  field_simp [q.1.ne',q.2.1.ne']
  ring

theorem actual_hinge_determinant (d : NorthLengthVariation) (h : NativeBranchAt d)
    (k : Fin 3) :
    northHingeDet d=(ringGram d k).spatial.a^2*(ringGram d k).spatial.c^2 := by
  have ap i j := (marked_apex_registered d k i j).symm.trans (marked_apex_is_realized d k h i j)
  unfold northHingeDet hingeGramDet
  change northHingeGram d (northSharedMark k false 1) (northSharedMark k false 1) *
    northHingeGram d (northSharedMark k false 2) (northSharedMark k false 2)-
    northHingeGram d (northSharedMark k false 1) (northSharedMark k false 2)^2=_
  rw [ap,ap,ap,ring_cell_point_one,ring_cell_point_two]
  simp only [lor_from_tuple,lorentzDot4]
  ring

def northU (d : NorthLengthVariation) (k : Fin 3) : ℝ :=
  northProjection d (northInLabel k) (northInLabel k)
def northV (d : NorthLengthVariation) (k : Fin 3) : ℝ :=
  northProjection d (northOutLabel k) (northOutLabel k)
def northCross (d : NorthLengthVariation) (k : Fin 3) : ℝ :=
  northProjection d (northInLabel k) (northOutLabel k)

theorem north_gram_entries_from_native (d : NorthLengthVariation) (h : NativeBranchAt d)
    (k : Fin 3) :
    northU d k=lorentzDot (inTime d k,inZ d k) (inTime d k,inZ d k) ∧
    northV d k=lorentzDot (0,outRadius d k) (0,outRadius d k) ∧
    northCross d k=lorentzDot (inTime d k,inZ d k) (0,outRadius d k) := by
  unfold northU northV northCross northInLabel northOutLabel
  rw [projected_north_gram_actual d h,projected_north_gram_actual d h,
    projected_north_gram_actual d h,ring_cell_point_three,ring_cell_point_four]
  exact ⟨rfl,rfl,rfl⟩

def northPlaneDet (d : NorthLengthVariation) (k : Fin 3) : ℝ :=
  inTime d k*outRadius d k

theorem native_order_is_positive (d : NorthLengthVariation) (h : NativeBranchAt d)
    (k : Fin 3) :
    0<northPlaneDet d k := by
  have he : timeSign (referenceFutureSide k)=transportedPlaneParity k := by
    fin_cases k <;> norm_num [timeSign,referenceFutureSide,transportedPlaneParity,referencePlaneParity]
  unfold northPlaneDet inTime outRadius LorentzGram.time
  rw [he]
  calc
    0 < √(ringGram d k).timePivot*(ringGram d k).spatial.f :=
      mul_pos (Real.sqrt_pos.2 ((h k).1 false).timelike)
        ((ringGram d k).spatial.pivot_roots_positive ((h k).1 false).facet).2.2
    _ = (transportedPlaneParity k)^2*(√(ringGram d k).timePivot*(ringGram d k).spatial.f) := by
      rw [transported_parity_sq,one_mul]
    _ = _ := by ring

theorem north_gram_strict (d : NorthLengthVariation) (h : NativeBranchAt d) (k : Fin 3) :
    0<northU d k ∧ 0<northV d k ∧
      northCross d k^2-northU d k*northV d k=northPlaneDet d k^2 := by
  obtain ⟨hu,hv,hg⟩ := north_gram_entries_from_native d h k
  rw [hu,hv,hg,normal_gram_discriminant]
  have hr : outRadius d k≠0 := (outFaceData d h k).ray_nonzero
  refine ⟨?_,?_,?_⟩
  · simpa [lorentzDot,pow_two,sub_eq_add_neg,add_comm] using native_incoming_margin d h k
  · simpa [lorentzDot,pow_two] using mul_self_pos.mpr hr
  · simp [orientedDet,northPlaneDet]

def northLengthTurn (d : NorthLengthVariation) (k : Fin 3) : ℝ :=
  canonicalGramTurn (northU d k) (northV d k) (northCross d k)

def northLengthDefect (d : NorthLengthVariation) : ℝ :=
  northLengthTurn d 0+northLengthTurn d 1+northLengthTurn d 2

/-- The cyclic local normal reading is the source's *positive-determinant*
length-action angle, with the actual marked order incoming then outgoing.
The determinant sign is proved, not set to agree with the action. -/
theorem north_length_turn_is_native (d : NorthLengthVariation) (h : NativeBranchAt d)
    (k : Fin 3) : northLengthTurn d k = -inBeta d k := by
  have rin : spacelikeRay (rayRadius (inTime d k) (inZ d k)) (axialSign (inZ d k)) (inBeta d k)
      = (inTime d k,inZ d k) := by
    obtain ⟨rx, rz⟩ := incoming_coords d h k
    exact Prod.ext (by simpa only [spacelikeRay,inRadius,mul_comm (rayRadius _ _)] using rx)
      (by simpa only [spacelikeRay,inRadius,mul_comm (rayRadius _ _)] using rz)
  have rout : spacelikeRay (ringGram d k).spatial.f (transportedPlaneParity k) 0 =
      (0,outRadius d k) := by
    simp [spacelikeRay,outRadius,mul_comm]
  have hd :
      0<orientedDet
        (spacelikeRay (rayRadius (inTime d k) (inZ d k)) (axialSign (inZ d k)) (inBeta d k))
        (spacelikeRay (ringGram d k).spatial.f (transportedPlaneParity k) 0) := by
    rw [rin,rout]
    simpa [orientedDet,northPlaneDet] using native_order_is_positive d h k
  obtain ⟨hu,hv,hg⟩ := north_gram_entries_from_native d h k
  unfold northLengthTurn
  rw [hu,hv,hg,←rin,←rout]
  simpa only [zero_sub] using canonical_turn_from_positive_circuit (inBeta d k) 0
    (rayRadius (inTime d k) (inZ d k)) (ringGram d k).spatial.f (axialSign (inZ d k))
    (transportedPlaneParity k) (Real.sqrt_pos.2 (native_incoming_margin d h k))
    ((ringGram d k).spatial.pivot_roots_positive ((h k).1 false).facet).2.2
    (axial_sign_sq _) (transported_parity_sq k) hd

theorem north_length_defect_is_native (d : NorthLengthVariation) (h : NativeBranchAt d) :
    northLengthDefect d=(actualMeasuredNativeRing d h).defect := by
  simp only [northLengthDefect,north_length_turn_is_native d h,MeasuredNorthRing.defect,
    actualMeasuredNativeRing,anchored_rapidity_formula,zero_sub]

#print axioms projected_north_gram_actual
#print axioms north_length_defect_is_native
end
end SAQG.Causal.FacetTransport
