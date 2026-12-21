import Causal.ActualOpenPoleSchlafli

/-! True registered chronological pole rows for 1→2, 2→3 and 1→3.
The next move uses V at its entrance and U at its exit, making its
entrance section literally the preceding exit section. No reflection
of the nonsymmetric geometry is assumed. -/
namespace SAQG.Causal.FacetTransport
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4200000

def chronologicalOldPole : ActualChronologicalSpan→Link
  | .second => .V
  | _ => .U
def chronologicalNewPole : ActualChronologicalSpan→Link
  | .second => .U
  | _ => .V
def chronControlSlot (s : ActualChronologicalSpan) (k : Fin 3) : Fin 11 :=
  if k=0 then 0 else if k=1 then oldLengthSlot (chronologicalOldPole s) else newLengthSlot (chronologicalNewPole s)
def chronControl (s : ActualChronologicalSpan) (k : Fin 3) : NorthLengthVariation :=
  fun j => if j=chronControlSlot s k then 1 else 0

theorem chron_control_zero (s : ActualChronologicalSpan) : chronControl s 0=northPoleImpulse := by
  funext i
  simp [chronControl,chronControlSlot,northPoleImpulse,Pi.single_apply]

private def chronControlRat (s : ActualChronologicalSpan) (k : Fin 3) (j : Fin 11) : ℚ :=
  if j=chronControlSlot s k then 1 else 0
private def newEdgeRateRat (s : ActualChronologicalSpan) (k : Fin 3) : TentVertex→TentVertex→ℚ
  | .old,.new | .new,.old => chronControlRat s k 0
  | .old,.shell i | .shell i,.old => chronControlRat s k (oldLengthSlot i)
  | .new,.shell i | .shell i,.new => chronControlRat s k (newLengthSlot i)
  | _,_ => 0

private def newApexRateRat (s : ActualChronologicalSpan) (k : Fin 3) (i j : TentVertex) : ℚ :=
  (newEdgeRateRat s k .old i+newEdgeRateRat s k .old j-newEdgeRateRat s k i j)/2

private def newPoleRateRat (s : ActualChronologicalSpan) (k : Fin 3) (i j : Link) : ℚ :=
  let A := poleApexOf (chronSq s)
  let u := chronSq s .old .new
  newApexRateRat s k (.shell i) (.shell j) -
    ((newApexRateRat s k (.shell i) .new*A .new (.shell j)+
      A (.shell i) .new*newApexRateRat s k .new (.shell j))*u -
      A (.shell i) .new*A .new (.shell j)*newEdgeRateRat s k .old .new)/u^2

private def newStarRateRat (s : ActualChronologicalSpan) (k : Fin 3) (h i j : Link) : ℚ :=
  let G := rationalPoleGram
  let Δ := newPoleRateRat s k
  Δ i j-(Δ i h*G h j+G i h*Δ h j)/G h h+G i h*G h j*Δ h h/(G h h)^2

private def newBracketRat (s : ActualChronologicalSpan) (k : Fin 3) (h i j : Link) : ℚ :=
  let G := rationalStarGram h
  let D := newStarRateRat s k h
  D i j-G i j/2*(D i i/G i i+D j j/G j j)

private def newBracketReal (s : ActualChronologicalSpan) (k : Fin 3) (h i j : Link) : ℝ :=
  let G := registeredStarGram (chronReference s) h
  let D := registeredStarSlope (chronReference s) (chronControl s k) h
  bracket (G i i) (G j j) (G i j) (D i i) (D j j) (D i j)

private theorem new_edge_rate_cast (s : ActualChronologicalSpan) (k : Fin 3) (i j : TentVertex) :
    northLengthChange (chronControl s k) i j=(newEdgeRateRat s k i j:ℝ) := by
  cases i <;> cases j <;> simp [northLengthChange,newEdgeRateRat,chronControl,chronControlRat]
  all_goals split <;> norm_num
private theorem new_apex_rate_cast (s : ActualChronologicalSpan) (k : Fin 3) (i j : TentVertex) :
    poleApexSlope (chronControl s k) i j=(newApexRateRat s k i j:ℝ) := by
  unfold poleApexSlope newApexRateRat
  push_cast
  simp only [new_edge_rate_cast]
private theorem new_pole_rate_cast (s : ActualChronologicalSpan) (k : Fin 3) (i j : Link) :
    registeredPoleSlope (chronReference s) (chronControl s k) i j=(newPoleRateRat s k i j:ℝ) := by
  unfold registeredPoleSlope newPoleRateRat poleApexOf
  push_cast
  simp only [new_apex_rate_cast,new_edge_rate_cast,exact_chronometric_length_read]
private theorem new_star_rate_cast (s : ActualChronologicalSpan) (k : Fin 3) (h i j : Link) :
    registeredStarSlope (chronReference s) (chronControl s k) h i j=(newStarRateRat s k h i j:ℝ) := by
  unfold registeredStarSlope newStarRateRat wedgeProjectionVariation
  push_cast
  simp only [new_pole_rate_cast,exact_chronological_projected_pole,registered_pole_gram_starts_at_rational]
private theorem new_bracket_cast (s : ActualChronologicalSpan) (k : Fin 3) (h i j : Link) :
    newBracketReal s k h i j=(newBracketRat s k h i j:ℝ) := by
  unfold newBracketReal newBracketRat bracket
  push_cast
  simp only [new_star_rate_cast,exact_chronological_projected_star,registered_star_gram_starts_at_rational]

def newClosedBracketSumRat (s : ActualChronologicalSpan) (k : Fin 3) : ClosedHingeIndex→ℚ
  | .inl h => let a (i : Fin 3) := newBracketRat s k (starPole h) (polarIn i) (polarOut i)
              a 0+a 1+a 2
  | .inr h => let a (i j : Bool) := newBracketRat s k (northEquator h) (otherEquator h i) (starPole j)
              (a false false+a false true)+(a true false+a true true)
def newClosedBracketExpectedRat (s : ActualChronologicalSpan) (k : Fin 3) : ClosedHingeIndex→ℚ
  | .inl _ => if k=0 then (match s with | .first => 9 | .second => 27 | .direct => 27/8) else 0
  | .inr _ => match s with
      | .first => if k=0 then 12 else if k=1 then 3 else -(3/2)
      | .second => if k=0 then 36 else if k=1 then 9/2 else -3
      | .direct => if k=0 then 9/2 else if k=1 then 9/4 else -(3/4)

theorem exact_chronological_bracket_tables (s : ActualChronologicalSpan) :
    ∀ (k : Fin 3) (h : ClosedHingeIndex),
      newClosedBracketSumRat s k h=newClosedBracketExpectedRat s k h := by
  cases s <;> decide +kernel

def chronVolumeSqRat (s : ActualChronologicalSpan) : ℚ :=
  (2999/400000000)*(chronNew s-chronOld s)^2

def chronClosedDiscRat (s : ActualChronologicalSpan) (h : ClosedHingeIndex) : ℚ :=
  let q := chronSq s
  let u := q .old .new
  let v := q .old (.shell (closedLink h))
  let w := q .new (.shell (closedLink h))
  2*u*v+2*u*w+2*v*w-u^2-v^2-w^2

private theorem chron_volume_pos : ∀ s : ActualChronologicalSpan, 0<chronVolumeSqRat s := by decide +kernel

private theorem chron_disc_positive (s : ActualChronologicalSpan) :
    ∀ h : ClosedHingeIndex, 0<chronClosedDiscRat s h := by cases s <;> decide +kernel

theorem exact_chronological_area_gap_rat (s : ActualChronologicalSpan) :
    ∀ h : ClosedHingeIndex, chronClosedDiscRat s h*refClosedGapRat h=4*chronVolumeSqRat s := by
  cases s <;> decide +kernel

def chronAreaNumeratorRat (s : ActualChronologicalSpan) (h : ClosedHingeIndex) : ℚ :=
  chronSq s .old (.shell (closedLink h))+chronSq s .new (.shell (closedLink h))-chronSq s .old .new

theorem exact_chronological_area_volume_factor (s : ActualChronologicalSpan) (h : ClosedHingeIndex) :
    closedArea (chronReference s) h*√(refClosedGapRat h:ℝ)=√(chronVolumeSqRat s:ℝ)/2 := by
  have D : 0≤(chronClosedDiscRat s h:ℝ) := by exact_mod_cast (chron_disc_positive s h).le
  have E : (chronClosedDiscRat s h:ℝ)*(refClosedGapRat h:ℝ)=4*(chronVolumeSqRat s:ℝ) := by
    exact_mod_cast exact_chronological_area_gap_rat s h
  have A : closedArea (chronReference s) h=√(chronClosedDiscRat s h:ℝ)/4 := by
    unfold closedArea hingeArea triangleDiscriminant chronClosedDiscRat
    push_cast
    simp only [exact_chronometric_length_read]
  rw [A,div_mul_eq_mul_div,← Real.sqrt_mul D,E,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  rw [show √(4:ℝ)=2 by norm_num]
  ring

private theorem chron_polar_gap (s : ActualChronologicalSpan) (h : Bool) (i : Fin 3) :
    polarGap (chronReference s) h i=(refClosedGapRat (.inl h):ℝ) := by
  rw [← actual_polar_fixed_reference_gap h i]
  simp only [polarGap,polarRayU,polarRayV,polarCross,exact_chronological_projected_star]
private theorem chron_equatorial_gap (s : ActualChronologicalSpan) (h : Fin 3) (a b : Bool) :
    eqGap (chronReference s) h a b=(refClosedGapRat (.inr h):ℝ) := by
  rw [← actual_equatorial_fixed_reference_gap h a b]
  simp only [eqGap,eqRaySq,eqPoleSq,eqCross,exact_chronological_projected_star]

theorem actual_chronological_contracted_star_slope (s : ActualChronologicalSpan) (k : Fin 3)
    (h : ClosedHingeIndex) :
    closedDefectSlope (chronReference s) (chronControl s k) h =
      -(1/√(refClosedGapRat h:ℝ))*(newClosedBracketExpectedRat s k h:ℝ) := by
  rw [← exact_chronological_bracket_tables s k h]
  cases h with
  | inl h =>
    unfold closedDefectSlope polarDefectSlope polarAngleSlope newClosedBracketSumRat
    simp only [chron_polar_gap]
    change -(1/√(refClosedGapRat (.inl h):ℝ))*newBracketReal s k (starPole h) (polarIn 0) (polarOut 0)+
      -(1/√(refClosedGapRat (.inl h):ℝ))*newBracketReal s k (starPole h) (polarIn 1) (polarOut 1)+
      -(1/√(refClosedGapRat (.inl h):ℝ))*newBracketReal s k (starPole h) (polarIn 2) (polarOut 2)=_
    simp only [new_bracket_cast,Rat.cast_add]
    ring
  | inr h =>
    unfold closedDefectSlope eqDefectSlope eqAngleSlope newClosedBracketSumRat
    simp only [chron_equatorial_gap]
    have C (a b : Bool) : eqAngleBracket (chronReference s) (chronControl s k) h a b =
      (newBracketRat s k (northEquator h) (otherEquator h a) (starPole b):ℝ) :=
      new_bracket_cast s k (northEquator h) (otherEquator h a) (starPole b)
    simp only [C,Rat.cast_add]
    ring

private theorem chronological_star_weight (s : ActualChronologicalSpan) (k : Fin 3) (h : ClosedHingeIndex) :
    closedAreaPole (chronReference s) h*closedDefectSlope (chronReference s) (chronControl s k) h =
    -((chronAreaNumeratorRat s h:ℝ)*(newClosedBracketExpectedRat s k h:ℝ))/(8*√(chronVolumeSqRat s:ℝ)) := by
  have a := (actual_closed_area_positive (chronReference s) (actual_chronological_closed_branch s) h).ne'
  have g : 0<(refClosedGapRat h:ℝ) := by exact_mod_cast reference_closed_gap_rat_pos h
  rw [actual_chronological_contracted_star_slope,closedAreaPole]
  simp only [exact_chronometric_length_read]
  have E : (chronAreaNumeratorRat s h:ℝ) =
      (chronSq s .old (.shell (closedLink h)):ℝ)+(chronSq s .new (.shell (closedLink h)):ℝ)-
        (chronSq s .old .new:ℝ) := by unfold chronAreaNumeratorRat; push_cast; rfl
  rw [← E]
  calc
    _ = -((chronAreaNumeratorRat s h:ℝ)*(newClosedBracketExpectedRat s k h:ℝ))/
        (16*(closedArea (chronReference s) h*√(refClosedGapRat h:ℝ))) := by
      field_simp [a,(Real.sqrt_pos.2 g).ne']
    _ = _ := by rw [exact_chronological_area_volume_factor]; ring

def chronologicalPoleCoefficient (s : ActualChronologicalSpan) (k : Fin 3) : ℚ :=
  match s with
  | .first => referencePoleCoefficientRat k
  | .second => if k=0 then -8183511009/200000000 else
      if k=1 then -6820565733/2000000000 else 2273521911/1000000000
  | .direct => if k=0 then -8139285009/1600000000 else
      if k=1 then -6783710733/4000000000 else 2261236911/4000000000

private theorem exact_chronological_pole_rat_sum (s : ActualChronologicalSpan) :
    ∀ k : Fin 3,
      -(∑ h : ClosedHingeIndex, chronAreaNumeratorRat s h*newClosedBracketExpectedRat s k h)/8 =
        chronologicalPoleCoefficient s k := by cases s <;> decide +kernel

def actualChronologicalPoleRow (s : ActualChronologicalSpan) (c : ℝ) (k : Fin 3) : ℝ :=
  c*(chronologicalPoleCoefficient s k:ℝ)/√(chronVolumeSqRat s:ℝ)

theorem exact_actual_chronological_pole_rows (s : ActualChronologicalSpan) (c : ℝ)
    (a : RegisteredOpenHinge→ℝ) (k : Fin 3) :
    fderiv ℝ (actualPoleMap c a) (chronReference s) (chronControl s k)=actualChronologicalPoleRow s c k := by
  rw [actual_flat_pole_row_at_strict_lengths _ _ (actual_chronological_closed_branch s)
    (actual_chronological_exterior_branch s) (exact_chronological_closed_defects_zero s)]
  unfold actualChronologicalPoleRow
  simp only [chronological_star_weight,← Finset.sum_div,Finset.sum_neg_distrib]
  have E : -((∑ h : ClosedHingeIndex, chronAreaNumeratorRat s h*newClosedBracketExpectedRat s k h):ℝ)/8 =
      (chronologicalPoleCoefficient s k:ℝ) := by exact_mod_cast exact_chronological_pole_rat_sum s k
  have p : √(chronVolumeSqRat s:ℝ)≠0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast chron_volume_pos s)
  rw [← E]
  field_simp [p]

#print axioms exact_chronological_bracket_tables
#print axioms exact_chronological_area_gap_rat
#print axioms exact_actual_chronological_pole_rows
end
end SAQG.Causal.FacetTransport
