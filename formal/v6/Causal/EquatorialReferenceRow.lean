import Causal.EquatorialVariation

/-! Evaluating the four actual E₁ wedge derivatives in the calibrated
rank-one tilted reference. Three independent directions needed by the
physical Schur entry are tested: u, m_U^-, and m_V^+. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section

theorem canonical_gram_turn_neg_cross (u v g : ℝ) (nz : g≠0) :
    canonicalGramTurn u v (-g) = -canonicalGramTurn u v g := by
  have f : GramSignedTurn (-1) u v g = -GramSignedTurn 1 u v g := by
    unfold GramSignedTurn
    rw [← Real.arsinh_neg]
    congr 1
    ring
  rcases lt_or_gt_of_ne nz with hn | hp
  · have h₀ : ¬ -g<0 := by linarith
    simpa only [canonicalGramTurn, normalGramSign,hn,h₀,ite_true,ite_false,GramSignedTurn,neg_sq,neg_neg]
      using (congrArg (fun x : ℝ => -x) f).symm
  · have hn : ¬g<0 := by linarith
    have h₀ : -g<0 := by linarith
    simpa only [canonicalGramTurn, normalGramSign,hn,h₀,ite_true,ite_false,GramSignedTurn,neg_sq] using f

theorem actual_equatorial_reference_is_flat (h : Fin 3) :
    eqDefect 0 h=0 := by
  have nz : (referenceEquatorCross h : ℝ)≠0 := by fin_cases h <;> norm_num [referenceEquatorCross]
  have E (a b : Bool) : eqTurn 0 h a b =
      canonicalGramTurn (referenceEquatorRaySq h) (referenceEquatorPolarRaySq h)
        (if a=b then referenceEquatorCross h else -referenceEquatorCross h) := by
    obtain ⟨hu,hv,hg⟩ := reference_real_equatorial_gram h a b
    unfold eqTurn
    rw [hu,hv,hg]
  unfold eqDefect
  rw [E,E,E,E]
  simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
    canonical_gram_turn_neg_cross _ _ _ nz,add_neg_cancel,neg_add_cancel,add_zero]

def referenceControlSlot (k : Fin 3) : Fin 11 :=
  match k.val with
  | 0 => 0
  | 1 => oldLengthSlot .U
  | _ => newLengthSlot .V

def referenceControl (k : Fin 3) : NorthLengthVariation := fun j => if j=referenceControlSlot k then 1 else 0

def e1ReferenceBracketSum (v : NorthLengthVariation) : ℝ :=
  (eqAngleBracket 0 v 0 false false+eqAngleBracket 0 v 0 false true)+
    (eqAngleBracket 0 v 0 true false+eqAngleBracket 0 v 0 true true)

def expectedEquatorialBracket (k : Fin 3) : ℝ :=
  if k=0 then 12 else if k=1 then 3 else -(3/2)

set_option maxHeartbeats 5000000 in
theorem E1_reference_actual_bracket_sum (k : Fin 3) :
    e1ReferenceBracketSum (referenceControl k) = expectedEquatorialBracket k := by
  unfold e1ReferenceBracketSum eqAngleBracket
  simp only [eqRaySq,eqPoleSq,eqCross,registered_star_gram_starts_at_rational,
    registeredStarSlope,wedgeProjectionVariation,registered_pole_gram_starts_at_rational,
    registeredPoleSlope,poleApexOf,zero_variation_is_registered_reference]
  fin_cases k <;> norm_num [bracket,referenceControl,referenceControlSlot,expectedEquatorialBracket,
    oldLengthSlot,newLengthSlot,poleApexSlope,northLengthChange,rationalStarGram,starGramOf,
    rationalPoleGram,poleGramOf,poleApexOf,referenceSquared,referenceMetric,referenceAlpha,
    obliqueReferencePoint,obliqueEuclidean,referenceTiltForm,northEquator,otherEquator,starPole,Fin.ext_iff]

theorem reference_actual_equator_branch : EquatorBranchAt (0 : NorthLengthVariation) :=
  ⟨ref_pole_positive,fun h => ⟨ref_equator_hinge_positive h,reference_equatorial_gram_strict h⟩⟩

/-- The reference E₁ four-cell orbit contributes to all three specific
Hessian directions, with the nonidentical factor set by its own gap. -/
theorem E1_reference_defect_three_actual_directions (k : Fin 3) :
    HasDerivAt (fun t => eqDefect (northLine 0 (referenceControl k) t) 0)
      (-(1/√(14995/3440364:ℝ))*expectedEquatorialBracket k) 0 := by
  have H := actual_equatorial_defect_derivative 0 (referenceControl k) reference_actual_equator_branch 0
  have eq : eqDefectSlope 0 (referenceControl k) 0 =
      -(1/√(14995/3440364:ℝ))*expectedEquatorialBracket k := by
    unfold eqDefectSlope eqAngleSlope
    simp only [reference_equatorial_gap_exact,referenceEquatorGap,ite_true]
    rw [← mul_add,← mul_add,← mul_add]
    exact congrArg (-(1/√(14995/3440364:ℝ))*·) (E1_reference_actual_bracket_sum k)
  rwa [eq] at H

#print axioms actual_equatorial_reference_is_flat
#print axioms E1_reference_defect_three_actual_directions
end
end SAQG.Causal.FacetTransport
