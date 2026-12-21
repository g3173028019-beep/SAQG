import Causal.ActualAllHeightPoleRates

/-! For every real-height span: exact normalized angular derivatives
as rational coefficient identities on all five actual closed stars,
checked for both opposite-pole orientations and not merely sampled. -/
namespace SAQG.Causal.FacetTransport
noncomputable section
set_option maxHeartbeats 2000000

def actualStarRateCoeff (b : Bool) (k : Fin 3) (h i j : Link) (m : Fin 6) : ℚ :=
  let G := rationalPoleGram
  let D := fun i j => actualPoleRateCoeff b k i j m
  D i j-(D i h*G h j+G i h*D h j)/G h h+G i h*G h j*D h h/(G h h)^2

def actualAngleBracketCoeff (b : Bool) (k : Fin 3) (h i j : Link) (m : Fin 6) : ℚ :=
  let G := rationalStarGram h
  let D := fun i j => actualStarRateCoeff b k h i j m
  D i j-G i j/2*(D i i/G i i+D j j/G j j)

def actualHeightAngleBracket (d v : NorthLengthVariation) (h i j : Link) : ℝ :=
  let G := registeredStarGram d h
  let D := registeredStarSlope d v h
  bracket (G i i) (G j j) (G i j) (D i i) (D j j) (D i j)

theorem actual_all_height_width_scaled_star_rate {x y : ℝ} (W : x<y) (b : Bool)
    (k : Fin 3) (h i j : Link) :
    (y-x)^2*registeredStarSlope (heightRegistration x y) (actualHeightControl b k) h i j =
      heightRateEval x (y-x) (actualStarRateCoeff b k h i j) := by
  let d := heightRegistration x y
  let v := actualHeightControl b k
  let G i j := (rationalPoleGram i j:ℝ)
  let D := registeredPoleSlope d v
  have Q (i j : Link) := actual_all_height_width_scaled_pole_gram_rate W b k i j
  unfold registeredStarSlope wedgeProjectionVariation
  simp only [actual_all_height_projected_pole W,registered_pole_gram_starts_at_rational]
  change (y-x)^2*(D i j-(D i h*G h j+G i h*D h j)/G h h+G i h*G h j*D h h/(G h h)^2)=_
  calc
    _ = (y-x)^2*D i j-((y-x)^2*D i h*G h j+G i h*((y-x)^2*D h j))/G h h+
        G i h*G h j*((y-x)^2*D h h)/(G h h)^2 := by ring
    _ = _ := by
      simp only [D,d,v,Q]
      unfold heightRateEval actualStarRateCoeff
      push_cast
      unfold G
      ring

theorem actual_all_height_width_scaled_bracket {x y : ℝ} (W : x<y) (b : Bool)
    (k : Fin 3) (h i j : Link) :
    (y-x)^2*actualHeightAngleBracket (heightRegistration x y) (actualHeightControl b k) h i j =
      heightRateEval x (y-x) (actualAngleBracketCoeff b k h i j) := by
  let d := heightRegistration x y
  let v := actualHeightControl b k
  let G := fun i j => (rationalStarGram h i j:ℝ)
  let D := registeredStarSlope d v h
  have Q (i j : Link) := actual_all_height_width_scaled_star_rate W b k h i j
  unfold actualHeightAngleBracket bracket
  simp only [actual_all_height_projected_star W,registered_star_gram_starts_at_rational]
  change (y-x)^2*(D i j-G i j/2*(D i i/G i i+D j j/G j j))=_
  calc
    _ = (y-x)^2*D i j-G i j/2*((y-x)^2*D i i/G i i+(y-x)^2*D j j/G j j) := by ring
    _ = _ := by
      simp only [D,d,v,Q]
      unfold heightRateEval actualAngleBracketCoeff
      push_cast
      unfold G
      ring

def actualClosedBracketCoeff (b : Bool) (k : Fin 3) (h : ClosedHingeIndex) (m : Fin 6) : ℚ :=
  match h with
  | .inl q =>
    let f i := actualAngleBracketCoeff b k (starPole q) (polarIn i) (polarOut i) m
    f 0+f 1+f 2
  | .inr q =>
    let f a p := actualAngleBracketCoeff b k (northEquator q) (otherEquator q a) (starPole p) m
    (f false false+f false true)+(f true false+f true true)

def expectedActualClosedBracketCoeff (k : Fin 3) (h : ClosedHingeIndex) : Fin 6→ℚ :=
  match h with
  | .inl _ => if k=0 then ![0,0,0,9/2,9/2,0] else 0
  | .inr _ => if k=0 then ![0,0,0,6,6,0] else
    if k=1 then ![0,0,0,0,3/2,3/2] else ![0,0,0,0,-3/2,0]

theorem actual_closed_all_height_bracket_coeff_table :
    ∀ (b : Bool) (k : Fin 3) (h : ClosedHingeIndex) (m : Fin 6),
      actualClosedBracketCoeff b k h m=expectedActualClosedBracketCoeff k h m := by
  decide +kernel

def allHeightExpectedBracket (x y : ℝ) (k : Fin 3) (h : ClosedHingeIndex) : ℝ :=
  match h with
  | .inl _ => if k=0 then (9/2)*x*y else 0
  | .inr _ => if k=0 then 6*x*y else if k=1 then (3/2)*y*(y-x) else -(3/2)*x*(y-x)

theorem actual_expected_bracket_coeff_read (x y : ℝ) (k : Fin 3) (h : ClosedHingeIndex) :
    heightRateEval x (y-x) (expectedActualClosedBracketCoeff k h)=allHeightExpectedBracket x y k h := by
  cases h <;> fin_cases k <;>
    norm_num [heightRateEval,expectedActualClosedBracketCoeff,allHeightExpectedBracket,Pi.zero_apply] <;> ring

private theorem actual_all_height_polar_gap {x y : ℝ} (W : x<y) (b : Bool) (i : Fin 3) :
    polarGap (heightRegistration x y) b i=(refClosedGapRat (.inl b):ℝ) := by
  rw [← actual_polar_fixed_reference_gap b i]
  simp only [polarGap,polarRayU,polarRayV,polarCross,actual_all_height_projected_star W]

private theorem actual_all_height_equatorial_gap {x y : ℝ} (W : x<y) (h : Fin 3) (a b : Bool) :
    eqGap (heightRegistration x y) h a b=(refClosedGapRat (.inr h):ℝ) := by
  rw [← actual_equatorial_fixed_reference_gap h a b]
  simp only [eqGap,eqRaySq,eqPoleSq,eqCross,actual_all_height_projected_star W]

theorem actual_all_height_defect_slope {x y : ℝ} (W : x<y) (b : Bool)
    (k : Fin 3) (h : ClosedHingeIndex) :
    (y-x)^2*closedDefectSlope (heightRegistration x y) (actualHeightControl b k) h =
      -(1/√(refClosedGapRat h:ℝ))*allHeightExpectedBracket x y k h := by
  let d := heightRegistration x y
  let v := actualHeightControl b k
  let z := -(1/√(refClosedGapRat h:ℝ))
  let E i j := actualHeightAngleBracket d v (closedLink h) i j
  have H (i j : Link) := actual_all_height_width_scaled_bracket W b k (closedLink h) i j
  have T : actualClosedBracketCoeff b k h=expectedActualClosedBracketCoeff k h :=
    funext (actual_closed_all_height_bracket_coeff_table b k h)
  rw [← actual_expected_bracket_coeff_read,← T]
  cases h with
  | inl q =>
    unfold closedDefectSlope polarDefectSlope polarAngleSlope
    simp only [actual_all_height_polar_gap W]
    change (y-x)^2*(z*E (polarIn 0) (polarOut 0)+z*E (polarIn 1) (polarOut 1)+z*E (polarIn 2) (polarOut 2))=_
    calc
      _ = z*((y-x)^2*E (polarIn 0) (polarOut 0)+(y-x)^2*E (polarIn 1) (polarOut 1)+
        (y-x)^2*E (polarIn 2) (polarOut 2)) := by ring
      _ = _ := by
        simp only [E,d,v,H]
        unfold actualClosedBracketCoeff heightRateEval
        push_cast
        simp only [closedLink,z]
        ring
  | inr q =>
    unfold closedDefectSlope eqDefectSlope eqAngleSlope
    simp only [actual_all_height_equatorial_gap W]
    change (y-x)^2*((z*E (otherEquator q false) (starPole false)+z*E (otherEquator q false) (starPole true))+
      (z*E (otherEquator q true) (starPole false)+z*E (otherEquator q true) (starPole true)))=_
    calc
      _ = z*(((y-x)^2*E (otherEquator q false) (starPole false)+(y-x)^2*E (otherEquator q false) (starPole true))+
        ((y-x)^2*E (otherEquator q true) (starPole false)+(y-x)^2*E (otherEquator q true) (starPole true))) := by ring
      _ = _ := by
        simp only [E,d,v,H]
        unfold actualClosedBracketCoeff heightRateEval
        push_cast
        simp only [closedLink,z]
        ring

#print axioms actual_all_height_width_scaled_star_rate
#print axioms actual_closed_all_height_bracket_coeff_table
#print axioms actual_all_height_defect_slope
end
end SAQG.Causal.FacetTransport
