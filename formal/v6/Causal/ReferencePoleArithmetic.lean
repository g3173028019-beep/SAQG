import Causal.ActualRegisteredSchlafli

/-! Source wedge:rows at the actual fixed nonsymmetric reference. Verified
rational computations use the independently perturbed registered squared
lengths and true three- and four-wedge stars, not a fitted endpoint Hessian. -/
namespace SAQG.Causal.FacetTransport
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def referenceCellVolumeSquare : ℝ := 2999/400000000

def referenceControlRat (k : Fin 3) (j : Fin 11) : ℚ :=
  if j=referenceControlSlot k then 1 else 0

def refEdgeRateRat (k : Fin 3) : TentVertex→TentVertex→ℚ
  | .old,.new | .new,.old => referenceControlRat k 0
  | .old,.shell i | .shell i,.old => referenceControlRat k (oldLengthSlot i)
  | .new,.shell i | .shell i,.new => referenceControlRat k (newLengthSlot i)
  | _,_ => 0

def refApexRateRat (k : Fin 3) (i j : TentVertex) : ℚ :=
  (refEdgeRateRat k .old i+refEdgeRateRat k .old j-refEdgeRateRat k i j)/2

def refPoleRateRat (k : Fin 3) (i j : Link) : ℚ :=
  let A := poleApexOf (referenceSquared ℚ)
  let u := referenceSquared ℚ .old .new
  refApexRateRat k (.shell i) (.shell j) -
    ((refApexRateRat k (.shell i) .new*A .new (.shell j)+
      A (.shell i) .new*refApexRateRat k .new (.shell j))*u -
      A (.shell i) .new*A .new (.shell j)*refEdgeRateRat k .old .new)/u^2

def refStarRateRat (k : Fin 3) (h i j : Link) : ℚ :=
  let G := rationalPoleGram
  let Δ := refPoleRateRat k
  Δ i j-(Δ i h*G h j+G i h*Δ h j)/G h h+G i h*G h j*Δ h h/(G h h)^2

def refBracketRat (k : Fin 3) (h i j : Link) : ℚ :=
  let G := rationalStarGram h
  let D := refStarRateRat k h
  D i j-G i j/2*(D i i/G i i+D j j/G j j)

def refBracketReal (k : Fin 3) (h i j : Link) : ℝ :=
  let G := registeredStarGram 0 h
  let D := registeredStarSlope 0 (referenceControl k) h
  bracket (G i i) (G j j) (G i j) (D i i) (D j j) (D i j)

private theorem ref_edge_rate_cast (k : Fin 3) (i j : TentVertex) :
    northLengthChange (referenceControl k) i j=(refEdgeRateRat k i j:ℝ) := by
  cases i <;> cases j <;> simp [northLengthChange, refEdgeRateRat,referenceControl,referenceControlRat]
  all_goals split <;> norm_num
private theorem ref_apex_rate_cast (k : Fin 3) (i j : TentVertex) :
    poleApexSlope (referenceControl k) i j=(refApexRateRat k i j:ℝ) := by
  unfold poleApexSlope refApexRateRat
  push_cast
  simp only [ref_edge_rate_cast]
private theorem ref_pole_rate_cast (k : Fin 3) (i j : Link) :
    registeredPoleSlope 0 (referenceControl k) i j=(refPoleRateRat k i j:ℝ) := by
  unfold registeredPoleSlope refPoleRateRat poleApexOf
  push_cast
  simp only [ref_apex_rate_cast,ref_edge_rate_cast,zero_variation_is_registered_reference]
private theorem ref_star_rate_cast (k : Fin 3) (h i j : Link) :
    registeredStarSlope 0 (referenceControl k) h i j=(refStarRateRat k h i j:ℝ) := by
  unfold registeredStarSlope refStarRateRat wedgeProjectionVariation
  push_cast
  simp only [ref_pole_rate_cast,registered_pole_gram_starts_at_rational]
private theorem ref_bracket_cast (k : Fin 3) (h i j : Link) :
    refBracketReal k h i j=(refBracketRat k h i j:ℝ) := by
  unfold refBracketReal refBracketRat bracket
  push_cast
  simp only [ref_star_rate_cast,registered_star_gram_starts_at_rational]

def refClosedBracketSumRat (k : Fin 3) : ClosedHingeIndex→ℚ
  | .inl h => let a (i : Fin 3) := refBracketRat k (starPole h) (polarIn i) (polarOut i)
              a 0+a 1+a 2
  | .inr h => let a (i j : Bool) := refBracketRat k (northEquator h) (otherEquator h i) (starPole j)
              (a false false+a false true)+(a true false+a true true)
def refClosedBracketExpectedRat (k : Fin 3) : ClosedHingeIndex→ℚ
  | .inl _ => if k=0 then 9 else 0
  | .inr _ => if k=0 then 12 else if k=1 then 3 else -(3/2)

theorem actual_reference_rational_bracket_table :
    ∀ (k : Fin 3) (h : ClosedHingeIndex),
      refClosedBracketSumRat k h=refClosedBracketExpectedRat k h := by
  decide +kernel

def refGapRat (h i j : Link) : ℚ :=
  rationalStarGram h i j ^ 2 - rationalStarGram h i i * rationalStarGram h j j

def refClosedGapRat : ClosedHingeIndex→ℚ
  | .inl _ => 14995/1843276
  | .inr h => referenceEquatorGap h

theorem reference_closed_gap_rat_pos : ∀ h : ClosedHingeIndex, 0<refClosedGapRat h := by
  decide +kernel

private theorem actual_polar_gap_rat_check : ∀ (h : Bool) (i : Fin 3),
    refGapRat (starPole h) (polarIn i) (polarOut i)=refClosedGapRat (.inl h) := by
  decide +kernel

theorem actual_polar_fixed_reference_gap (h : Bool) (i : Fin 3) :
    polarGap 0 h i = (refClosedGapRat (.inl h):ℝ) := by
  rw [← actual_polar_gap_rat_check h i]
  unfold polarGap polarRayU polarRayV polarCross refGapRat
  push_cast
  simp only [registered_star_gram_starts_at_rational]

theorem actual_equatorial_fixed_reference_gap (h : Fin 3) (a b : Bool) :
    eqGap 0 h a b=(refClosedGapRat (.inr h):ℝ) := by
  rw [reference_equatorial_gap_exact]
  fin_cases h <;> norm_num [refClosedGapRat,referenceEquatorGap]

def refClosedDiscriminantRat (h : ClosedHingeIndex) : ℚ :=
  let s := referenceSquared ℚ
  let u := s .old .new
  let v := s .old (.shell (closedLink h))
  let w := s .new (.shell (closedLink h))
  2*u*v+2*u*w+2*v*w-u^2-v^2-w^2

theorem reference_closed_discriminant_rat_pos :
    ∀ h : ClosedHingeIndex, 0<refClosedDiscriminantRat h := by decide +kernel

theorem exact_reference_area_gap_rat :
    ∀ h : ClosedHingeIndex, refClosedDiscriminantRat h*refClosedGapRat h=4*(2999/400000000) := by
  decide +kernel

def refClosedAreaNumeratorRat (h : ClosedHingeIndex) : ℚ :=
  referenceSquared ℚ .old (.shell (closedLink h))+
    referenceSquared ℚ .new (.shell (closedLink h))-referenceSquared ℚ .old .new

theorem actual_reference_area_volume_factor (h : ClosedHingeIndex) :
    closedArea 0 h*√(refClosedGapRat h:ℝ)=√referenceCellVolumeSquare/2 := by
  have D : 0≤(refClosedDiscriminantRat h:ℝ) := by
    exact_mod_cast (reference_closed_discriminant_rat_pos h).le
  have E : (refClosedDiscriminantRat h:ℝ)*(refClosedGapRat h:ℝ)=4*referenceCellVolumeSquare := by
    unfold referenceCellVolumeSquare
    have E := congrArg (fun q : ℚ => (q:ℝ)) (exact_reference_area_gap_rat h)
    push_cast at E
    exact E
  have A : closedArea 0 h=√(refClosedDiscriminantRat h:ℝ)/4 := by
    unfold closedArea hingeArea triangleDiscriminant refClosedDiscriminantRat
    push_cast
    simp only [zero_variation_is_registered_reference]
  rw [A,div_mul_eq_mul_div,← Real.sqrt_mul D,E,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  rw [show √(4:ℝ)=2 by norm_num]
  ring

theorem actual_reference_contracted_star_slope (k : Fin 3) (h : ClosedHingeIndex) :
    closedDefectSlope 0 (referenceControl k) h =
      -(1/√(refClosedGapRat h:ℝ))*(refClosedBracketExpectedRat k h:ℝ) := by
  rw [← actual_reference_rational_bracket_table k h]
  cases h with
  | inl h =>
    unfold closedDefectSlope polarDefectSlope polarAngleSlope refClosedBracketSumRat
    simp only [actual_polar_fixed_reference_gap]
    change -(1/√(refClosedGapRat (.inl h):ℝ))*refBracketReal k (starPole h) (polarIn 0) (polarOut 0)+
      -(1/√(refClosedGapRat (.inl h):ℝ))*refBracketReal k (starPole h) (polarIn 1) (polarOut 1)+
      -(1/√(refClosedGapRat (.inl h):ℝ))*refBracketReal k (starPole h) (polarIn 2) (polarOut 2)=_
    simp only [ref_bracket_cast,Rat.cast_add]
    ring
  | inr h =>
    unfold closedDefectSlope eqDefectSlope eqAngleSlope refClosedBracketSumRat
    simp only [actual_equatorial_fixed_reference_gap]
    have C (a b : Bool) : eqAngleBracket 0 (referenceControl k) h a b =
      (refBracketRat k (northEquator h) (otherEquator h a) (starPole b):ℝ) :=
      ref_bracket_cast k (northEquator h) (otherEquator h a) (starPole b)
    simp only [C,Rat.cast_add]
    ring

theorem actual_reference_contracted_star_weight (k : Fin 3) (h : ClosedHingeIndex) :
    closedAreaPole 0 h*closedDefectSlope 0 (referenceControl k) h =
    -((refClosedAreaNumeratorRat h:ℝ)*(refClosedBracketExpectedRat k h:ℝ))/(8*√referenceCellVolumeSquare) := by
  have a := (actual_closed_area_positive 0 actual_closed_reference_branch h).ne'
  have g : 0<(refClosedGapRat h:ℝ) := by exact_mod_cast reference_closed_gap_rat_pos h
  rw [actual_reference_contracted_star_slope,closedAreaPole]
  simp only [zero_variation_is_registered_reference]
  have E : (refClosedAreaNumeratorRat h:ℝ) =
      (referenceSquared ℚ .old (.shell (closedLink h)):ℝ)+
      (referenceSquared ℚ .new (.shell (closedLink h)):ℝ)-(referenceSquared ℚ .old .new:ℝ) := by
    unfold refClosedAreaNumeratorRat
    push_cast
    rfl
  rw [← E]
  calc
    _ = -((refClosedAreaNumeratorRat h:ℝ)*(refClosedBracketExpectedRat k h:ℝ))/
        (16*(closedArea 0 h*√(refClosedGapRat h:ℝ))) := by
      field_simp [a,(Real.sqrt_pos.2 g).ne']
    _ = _ := by rw [actual_reference_area_volume_factor]; ring

def referencePoleCoefficientRat (k : Fin 3) : ℚ :=
  if k=0 then -2708181003/200000000 else
  if k=1 then -2257141911/1000000000 else 2257141911/2000000000

private theorem exact_reference_pole_rat_sum :
    ∀ k : Fin 3,
      -(∑ h : ClosedHingeIndex, refClosedAreaNumeratorRat h*refClosedBracketExpectedRat k h)/8 =
        referencePoleCoefficientRat k := by
  decide +kernel

theorem exact_actual_reference_pole_row (charge : ℝ) (k : Fin 3) :
    closedReferencePoleRow charge (referenceControl k) =
    charge*(referencePoleCoefficientRat k:ℝ)/√referenceCellVolumeSquare := by
  unfold closedReferencePoleRow
  simp only [actual_reference_contracted_star_weight,← Finset.sum_div,Finset.sum_neg_distrib]
  have E : -((∑ h : ClosedHingeIndex, refClosedAreaNumeratorRat h*refClosedBracketExpectedRat k h):ℝ)/8 =
      (referencePoleCoefficientRat k:ℝ) := by exact_mod_cast exact_reference_pole_rat_sum k
  have p : √referenceCellVolumeSquare≠0 := Real.sqrt_ne_zero'.2 (by norm_num [referenceCellVolumeSquare])
  rw [← E]
  field_simp [p]

theorem exact_actual_anchored_reference_pole_hessian (charge : ℝ) (anchor : RegisteredOpenHinge→ℝ)
    (k : Fin 3) :
    lengthDirectional (fullPoleGradientWithExterior charge (registeredExteriorAction charge anchor))
      0 (referenceControl k) =
      charge*(referencePoleCoefficientRat k:ℝ)/√referenceCellVolumeSquare := by
  rw [actual_anchored_reference_pole_hessian,exact_actual_reference_pole_row]

#print axioms actual_reference_rational_bracket_table
#print axioms actual_reference_area_volume_factor
#print axioms exact_actual_anchored_reference_pole_hessian
end
end SAQG.Causal.FacetTransport
