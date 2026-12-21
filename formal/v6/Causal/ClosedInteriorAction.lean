import Causal.ClosedPolarAngles
import Causal.EquatorialReferenceRow

/-! The complete *closed interior* sector of wedge:row. It is assembled
from both polar rings and all three four-cell equatorial rings. The
isolated closed action has angular work in its derivative; it does not
obey the all-hinge Schläfli cancellation by itself. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology BigOperators
noncomputable section

abbrev ClosedHingeIndex := Bool ⊕ Fin 3

def closedLink : ClosedHingeIndex → Link
  | .inl b => starPole b
  | .inr k => northEquator k

theorem closed_index_labels_bijective : Function.Bijective closedLink := by
  constructor
  · intro i j
    cases i <;> cases j <;> rename_i a b <;> revert a b <;> decide
  · intro i
    cases i
    · exact ⟨.inr 0,rfl⟩
    · exact ⟨.inr 1,rfl⟩
    · exact ⟨.inr 2,rfl⟩
    · exact ⟨.inl false,rfl⟩
    · exact ⟨.inl true,rfl⟩

abbrev ClosedBranchAt (d : NorthLengthVariation) : Prop := EquatorBranchAt d ∧ PolarBranchAt d

theorem actual_all_closed_stars_common_open :
    ∃ S : Set NorthLengthVariation, IsOpen S ∧ (0 : NorthLengthVariation)∈S ∧
      ∀ d∈S, ClosedBranchAt d := by
  obtain ⟨S,ho,h0,hS⟩ := actual_equatorial_star_common_open
  have HS : ∀ᶠ d in 𝓝 (0 : NorthLengthVariation), d∈S := ho.mem_nhds h0
  have E : ∀ᶠ d in 𝓝 (0 : NorthLengthVariation), EquatorBranchAt d :=
    HS.mono fun d hd => hS d hd
  have J : {d : NorthLengthVariation | ClosedBranchAt d}∈𝓝 0 :=
    E.and actual_polar_branch_eventually_open
  obtain ⟨U,hU,hu,h0'⟩ := mem_nhds_iff.1 J
  exact ⟨U,hu,h0',fun _ hd => hU hd⟩

theorem actual_closed_reference_branch : ClosedBranchAt (0 : NorthLengthVariation) :=
  ⟨reference_actual_equator_branch,actual_polar_reference_gram_strict⟩

def closedDefect (d : NorthLengthVariation) : ClosedHingeIndex → ℝ
  | .inl b => polarDefect d b
  | .inr k => eqDefect d k

def closedDefectSlope (d v : NorthLengthVariation) : ClosedHingeIndex → ℝ
  | .inl b => polarDefectSlope d v b
  | .inr k => eqDefectSlope d v k

theorem actual_closed_defects_reference_zero (i : ClosedHingeIndex) : closedDefect 0 i=0 := by
  cases i with
  | inl b => exact actual_polar_reference_defect_zero b
  | inr h => exact actual_equatorial_reference_is_flat h

theorem actual_closed_defect_derivative (d v : NorthLengthVariation) (B : ClosedBranchAt d)
    (i : ClosedHingeIndex) :
    HasDerivAt (fun t => closedDefect (northLine d v t) i) (closedDefectSlope d v i) 0 := by
  cases i with
  | inl b => exact actual_polar_defect_derivative d v B.2 B.1.1.ne' b
  | inr h => exact actual_equatorial_defect_derivative d v B.1 h

private theorem actual_turn_joint_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    {U V G : NorthLengthVariation→ℝ} (DU : ContDiffAt ℝ n U d) (DV : ContDiffAt ℝ n V d)
    (DG : ContDiffAt ℝ n G d) (hu : 0<U d) (hv : 0<V d) (hg : 0<(G d)^2-U d*V d) :
    ContDiffAt ℝ n (fun p => canonicalGramTurn (U p) (V p) (G p)) d := by
  have hne := gram_cross_nonzero_of_strict_gap hu hv hg
  have ev : ∀ᶠ p in 𝓝 d, normalGramSign (G p)=normalGramSign (G d) := by
    rcases lt_or_gt_of_ne hne with hn | hp
    · filter_upwards [DG.continuousAt.eventually (eventually_lt_nhds hn)] with p hp
      simp [normalGramSign,hn,hp]
    · filter_upwards [DG.continuousAt.eventually (eventually_gt_nhds hp)] with p hp'
      simp [normalGramSign,not_lt_of_gt hp,not_lt_of_gt hp']
  have nr : ContDiffAt ℝ n (fun p => -normalGramSign (G d)*√(G p^2-U p*V p)) d :=
    contDiffAt_const.mul (((DG.pow 2).sub (DU.mul DV)).sqrt hg.ne')
  have dr := (DU.sqrt hu.ne').mul (DV.sqrt hv.ne')
  have q := nr.div dr (mul_ne_zero (Real.sqrt_pos.2 hu).ne' (Real.sqrt_pos.2 hv).ne')
  have a : ContDiff ℝ n Real.arsinh := Real.contDiff_arsinh
  refine (a.contDiffAt.comp d q).congr_of_eventuallyEq ?_
  filter_upwards [ev] with p hp
  simp only [canonicalGramTurn,GramSignedTurn,hp,Function.comp_apply,Pi.div_apply]

set_option maxHeartbeats 800000 in
theorem actual_closed_defect_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation) (B : ClosedBranchAt d)
    (i : ClosedHingeIndex) : ContDiffAt ℝ n (fun q => closedDefect q i) d := by
  have p := B.1.1.ne'
  cases i with
  | inl b =>
    have R (i j : Link) := registered_star_gram_smooth n d p _ (B.2 b).1.ne' i j
    have T (k : Fin 3) : ContDiffAt ℝ n (fun q => polarTurn q b k) d := by
      obtain ⟨hu,hv,hg⟩ := (B.2 b).2 k
      exact actual_turn_joint_smooth n d (R (polarIn k) (polarIn k))
        (R (polarOut k) (polarOut k)) (R (polarIn k) (polarOut k)) hu hv hg
    exact ((T 0).add (T 1)).add (T 2)
  | inr h =>
    have R (i j : Link) := registered_star_gram_smooth n d p _ (B.1.2 h).1.ne' i j
    have T (a b : Bool) : ContDiffAt ℝ n (fun q => eqTurn q h a b) d := by
      obtain ⟨hu,hv,hg⟩ := (B.1.2 h).2 a b
      exact actual_turn_joint_smooth n d (R (otherEquator h a) (otherEquator h a))
        (R (starPole b) (starPole b)) (R (otherEquator h a) (starPole b)) hu hv hg
    exact ((T false false).add (T false true)).add ((T true false).add (T true true))

def closedArea (d : NorthLengthVariation) (i : ClosedHingeIndex) : ℝ :=
  hingeArea (referenceVaried d .old .new) (referenceVaried d .old (.shell (closedLink i)))
    (referenceVaried d .new (.shell (closedLink i)))

def closedAreaPole (d : NorthLengthVariation) (i : ClosedHingeIndex) : ℝ :=
  (referenceVaried d .old (.shell (closedLink i))+referenceVaried d .new (.shell (closedLink i))-
    referenceVaried d .old .new)/(16*closedArea d i)

theorem closed_hinge_denominator_positive (d : NorthLengthVariation) (B : ClosedBranchAt d)
    (i : ClosedHingeIndex) : 0<registeredPoleGram d (closedLink i) (closedLink i) := by
  cases i with
  | inl b => exact (B.2 b).1
  | inr h => exact (B.1.2 h).1

theorem actual_closed_area_discriminant (d : NorthLengthVariation) (i : ClosedHingeIndex)
    (p : referenceVaried d .old .new≠0) :
    triangleDiscriminant (referenceVaried d .old .new)
      (referenceVaried d .old (.shell (closedLink i)))
      (referenceVaried d .new (.shell (closedLink i))) =
      4*referenceVaried d .old .new*registeredPoleGram d (closedLink i) (closedLink i) := by
  unfold triangleDiscriminant registeredPoleGram poleGramOf poleApexOf
  rw [referenceLength_symm d (.shell (closedLink i)) .new,referenceLength_diag d (.shell (closedLink i))]
  field_simp [p]
  ring

theorem actual_closed_area_positive (d : NorthLengthVariation) (B : ClosedBranchAt d)
    (i : ClosedHingeIndex) : 0<closedArea d i := by
  unfold closedArea hingeArea
  rw [actual_closed_area_discriminant d i B.1.1.ne']
  exact div_pos (Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) B.1.1)
    (closed_hinge_denominator_positive d B i))) (by norm_num)

theorem actual_closed_area_pole_derivative (d : NorthLengthVariation) (B : ClosedBranchAt d)
    (i : ClosedHingeIndex) :
    HasDerivAt (fun t => closedArea (northLine d northPoleImpulse t) i) (closedAreaPole d i) 0 := by
  let a := referenceVaried d .old .new
  let b := referenceVaried d .old (.shell (closedLink i))
  let c := referenceVaried d .new (.shell (closedLink i))
  have E (t : ℝ) : closedArea (northLine d northPoleImpulse t) i=coneArea a b c 1 0 t := by
    unfold closedArea coneArea squareLengthPath a b c
    rw [reference_length_line_value,reference_length_line_value,reference_length_line_value]
    generalize closedLink i = h
    cases h <;> simp [northPoleImpulse,northLengthChange,oldLengthSlot,newLengthSlot]
  have P : 0<triangleDiscriminant (squareLengthPath a 1 0) (squareLengthPath b 0 0) c := by
    simp only [a,b,c,squareLengthPath,zero_mul,add_zero,actual_closed_area_discriminant d i B.1.1.ne']
    exact mul_pos (mul_pos (by norm_num) B.1.1) (closed_hinge_denominator_positive d B i)
  have EQ : closedAreaPole d i=coneAreaSlope a b c 1 0 0 := by
    unfold closedAreaPole coneAreaSlope coneNumerator coneArea squareLengthPath a b c closedArea
    simp
  exact EQ.symm ▸ (cone_area_derivative a b c 1 0 0 P).congr_of_eventuallyEq
    (Eventually.of_forall E)

theorem actual_closed_area_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (B : ClosedBranchAt d) (i : ClosedHingeIndex) :
    ContDiffAt ℝ n (fun q => closedArea q i) d := by
  have C : ContDiffAt ℝ n (fun q => 4*referenceVaried q .old .new*
      registeredPoleGram q (closedLink i) (closedLink i)) d :=
    ((contDiffAt_const : ContDiffAt ℝ n (fun _ : NorthLengthVariation => (4:ℝ)) d).mul
      (north_length_entry_smooth n .old .new).contDiffAt).mul
      (registered_pole_gram_smooth n d B.1.1.ne' _ _)
  have cb : (4:ℝ)*referenceVaried d .old .new*
      registeredPoleGram d (closedLink i) (closedLink i) ≠0 :=
    (mul_pos (mul_pos (by norm_num) B.1.1) (closed_hinge_denominator_positive d B i)).ne'
  have ev : ∀ᶠ q in 𝓝 d, referenceVaried q .old .new≠0 :=
    (varied_squared_length_continuous .old .new).continuousAt.eventually_ne B.1.1.ne'
  refine ((C.sqrt cb).div_const 4).congr_of_eventuallyEq ?_
  filter_upwards [ev] with q hq
  simp only [closedArea,hingeArea,actual_closed_area_discriminant q i hq]

theorem actual_closed_area_pole_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (B : ClosedBranchAt d) (i : ClosedHingeIndex) :
    ContDiffAt ℝ n (fun q => closedAreaPole q i) d := by
  unfold closedAreaPole
  exact (((north_length_entry_smooth n .old (.shell (closedLink i))).add
    (north_length_entry_smooth n .new (.shell (closedLink i)))).sub
    (north_length_entry_smooth n .old .new)).contDiffAt.div
    (contDiffAt_const.mul (actual_closed_area_smooth n d B i))
    (mul_ne_zero (by norm_num) (actual_closed_area_positive d B i).ne')

def closedAction (charge : ℝ) (d : NorthLengthVariation) : ℝ :=
  charge*∑ i : ClosedHingeIndex, closedArea d i*closedDefect d i

set_option maxHeartbeats 800000 in
theorem actual_closed_action_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (B : ClosedBranchAt d) (charge : ℝ) : ContDiffAt ℝ n (closedAction charge) d :=
  contDiffAt_const.mul (ContDiffAt.sum (fun i _ =>
    (actual_closed_area_smooth n d B i).mul (actual_closed_defect_smooth n d B i)))

#print axioms actual_all_closed_stars_common_open
#print axioms actual_closed_action_smooth
end
end SAQG.Causal.FacetTransport
