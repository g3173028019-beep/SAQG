import Causal.EquatorialStar
import Causal.CanonicalAngleSlope
import Causal.NorthPoleContribution

/-! Signed differentiated action angles of the actual four-cell
equatorial stars. All inputs here are from the same eleven independent
squared lengths as the north witness, not copies of north-star rows. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section

theorem ref_pole_positive : 0<referenceVaried 0 .old .new := by
  rw [zero_variation_is_registered_reference,reference_rational_pole_square]
  norm_num

theorem ref_equator_hinge_positive (h : Fin 3) :
    0<registeredPoleGram 0 (northEquator h) (northEquator h) := by
  rw [registered_pole_gram_starts_at_rational,reference_equatorial_hinge_squares]
  fin_cases h <;> norm_num [referenceEquatorHingeSq]

theorem pole_apex_smooth (n : WithTop ℕ∞) (i j : TentVertex) :
    ContDiff ℝ n (fun d : NorthLengthVariation => poleApexOf (referenceVaried d) i j) := by
  unfold poleApexOf
  exact (((north_length_entry_smooth n .old i).add (north_length_entry_smooth n .old j)).sub
    (north_length_entry_smooth n i j)).div_const 2

theorem registered_pole_gram_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (h : referenceVaried d .old .new ≠ 0) (i j : Link) :
    ContDiffAt ℝ n (fun q => registeredPoleGram q i j) d := by
  unfold registeredPoleGram poleGramOf
  exact (pole_apex_smooth n (.shell i) (.shell j)).contDiffAt.sub
    (((pole_apex_smooth n (.shell i) .new).mul (pole_apex_smooth n .new (.shell j))).contDiffAt.div
      (north_length_entry_smooth n .old .new).contDiffAt h)

theorem registered_star_gram_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (p : referenceVaried d .old .new ≠ 0) (s : Link) (h : registeredPoleGram d s s ≠ 0)
    (i j : Link) : ContDiffAt ℝ n (fun q => registeredStarGram q s i j) d :=
  (registered_pole_gram_smooth n d p i j).sub
    (((registered_pole_gram_smooth n d p i s).mul (registered_pole_gram_smooth n d p s j)).div
      (registered_pole_gram_smooth n d p s s) h)

abbrev EquatorBranchAt (d : NorthLengthVariation) : Prop :=
  0<referenceVaried d .old .new ∧
    ∀ (h : Fin 3), 0<registeredPoleGram d (northEquator h) (northEquator h) ∧
      ∀ a b, 0<eqRaySq d h a ∧ 0<eqPoleSq d h b ∧ 0<eqGap d h a b

/-- The three distinct reference Gram margins are strict on a common
open set in the same eleven variables. -/
theorem actual_equatorial_star_common_open :
    ∃ S : Set NorthLengthVariation, IsOpen S ∧ (0:NorthLengthVariation)∈S ∧
      ∀ d∈S, EquatorBranchAt d := by
  have p := ref_pole_positive
  have e : ∀ᶠ d : NorthLengthVariation in 𝓝 0, EquatorBranchAt d := by
    refine Filter.Eventually.and
      ((varied_squared_length_continuous .old .new).continuousAt.eventually (eventually_gt_nhds p)) ?_
    refine Filter.eventually_all.2 fun h => ?_
    have h0 := ref_equator_hinge_positive h
    refine Filter.Eventually.and
      ((registered_pole_gram_smooth 1 0 p.ne' _ _).continuousAt.eventually (eventually_gt_nhds h0)) ?_
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
    obtain ⟨u,v,g⟩ := reference_equatorial_gram_strict h a b
    have U : ContinuousAt (fun d => eqRaySq d h a) 0 :=
      (registered_star_gram_smooth 1 0 p.ne' _ h0.ne' _ _).continuousAt
    have V : ContinuousAt (fun d => eqPoleSq d h b) 0 :=
      (registered_star_gram_smooth 1 0 p.ne' _ h0.ne' _ _).continuousAt
    have C : ContinuousAt (fun d => eqCross d h a b) 0 :=
      (registered_star_gram_smooth 1 0 p.ne' _ h0.ne' _ _).continuousAt
    have D : ContinuousAt (fun d => eqGap d h a b) 0 := (C.pow 2).sub (U.mul V)
    exact (U.eventually (eventually_gt_nhds u)).and
      ((V.eventually (eventually_gt_nhds v)).and (D.eventually (eventually_gt_nhds g)))
  have hn : {d : NorthLengthVariation | EquatorBranchAt d} ∈ 𝓝 0 := e
  obtain ⟨S,hS,hs,h0⟩ := mem_nhds_iff.1 hn
  exact ⟨S,hs,h0,fun d hd => hS hd⟩

theorem reference_length_line_value (d v : NorthLengthVariation) (i j : TentVertex) (t : ℝ) :
    referenceVaried (northLine d v t) i j =
      referenceVaried d i j + t*northLengthChange v i j := by
  cases i <;> cases j <;>
    simp [referenceVaried,northLengthChange,northLine,Pi.add_apply,add_assoc]

theorem reference_length_line_derivative (d v : NorthLengthVariation) (i j : TentVertex) :
    HasDerivAt (fun t => referenceVaried (northLine d v t) i j) (northLengthChange v i j) 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).mul_const (northLengthChange v i j)).const_add (referenceVaried d i j)
  simpa only [id_eq,one_mul,←reference_length_line_value] using h

def poleApexSlope (v : NorthLengthVariation) (i j : TentVertex) : ℝ :=
  (northLengthChange v .old i+northLengthChange v .old j-northLengthChange v i j)/2

theorem pole_apex_line_derivative (d v : NorthLengthVariation) (i j : TentVertex) :
    HasDerivAt (fun t => poleApexOf (referenceVaried (northLine d v t)) i j) (poleApexSlope v i j) 0 :=
  (((reference_length_line_derivative d v .old i).add
    (reference_length_line_derivative d v .old j)).sub (reference_length_line_derivative d v i j)).div_const 2

def registeredPoleSlope (d v : NorthLengthVariation) (i j : Link) : ℝ :=
  let A := poleApexOf (referenceVaried d)
  let u := referenceVaried d .old .new
  poleApexSlope v (.shell i) (.shell j) -
    ((poleApexSlope v (.shell i) .new*A .new (.shell j)+
      A (.shell i) .new*poleApexSlope v .new (.shell j))*u -
      A (.shell i) .new*A .new (.shell j)*northLengthChange v .old .new)/u^2

theorem registered_pole_line_derivative (d v : NorthLengthVariation)
    (p : referenceVaried d .old .new ≠ 0) (i j : Link) :
    HasDerivAt (fun t => registeredPoleGram (northLine d v t) i j) (registeredPoleSlope d v i j) 0 := by
  have dp : referenceVaried (northLine d v 0) .old .new≠0 := by simpa only [north_line_zero] using p
  have h := (pole_apex_line_derivative d v (.shell i) (.shell j)).sub
    (((pole_apex_line_derivative d v (.shell i) .new).mul
       (pole_apex_line_derivative d v .new (.shell j))).div
      (reference_length_line_derivative d v .old .new) dp)
  have h' := h.congr_of_eventuallyEq
    (f₁ := fun t => registeredPoleGram (northLine d v t) i j)
    (Filter.Eventually.of_forall (fun _ => by rfl))
  simpa only [registeredPoleSlope,north_line_zero,Pi.mul_apply] using h'

def registeredStarSlope (d v : NorthLengthVariation) (h i j : Link) : ℝ :=
  wedgeProjectionVariation (registeredPoleGram d) (registeredPoleSlope d v) h i j

theorem registered_star_line_derivative (d v : NorthLengthVariation)
    (p : referenceVaried d .old .new ≠ 0) (h i j : Link) (hp : registeredPoleGram d h h≠0) :
    HasDerivAt (fun t => registeredStarGram (northLine d v t) h i j)
      (registeredStarSlope d v h i j) 0 := by
  have hp' : registeredPoleGram (northLine d v 0) h h≠0 := by simpa only [north_line_zero] using hp
  have H := projected_gram_derivative (fun t => registeredPoleGram (northLine d v t))
    (registeredPoleSlope d v) h i j hp' (registered_pole_line_derivative d v p)
  simpa only [north_line_zero,registeredStarSlope,registeredStarGram,starGramOf,wedgeProjection] using H

def eqTurn (d : NorthLengthVariation) (h : Fin 3) (a b : Bool) : ℝ :=
  canonicalGramTurn (eqRaySq d h a) (eqPoleSq d h b) (eqCross d h a b)

def eqDefect (d : NorthLengthVariation) (h : Fin 3) : ℝ :=
  (eqTurn d h false false+eqTurn d h false true)+(eqTurn d h true false+eqTurn d h true true)

def eqAngleBracket (d v : NorthLengthVariation) (h : Fin 3) (a b : Bool) : ℝ :=
  let dG := registeredStarSlope d v (northEquator h)
  let i := otherEquator h a
  let j := starPole b
  bracket (eqRaySq d h a) (eqPoleSq d h b) (eqCross d h a b)
    (dG i i) (dG j j) (dG i j)

def eqAngleSlope (d v : NorthLengthVariation) (h : Fin 3) (a b : Bool) : ℝ :=
  -(1/√(eqGap d h a b))*eqAngleBracket d v h a b

set_option maxHeartbeats 800000 in
theorem actual_equatorial_angle_derivative (d v : NorthLengthVariation) (branch : EquatorBranchAt d)
    (h : Fin 3) (a b : Bool) :
    HasDerivAt (fun t => eqTurn (northLine d v t) h a b) (eqAngleSlope d v h a b) 0 := by
  obtain ⟨hu,hv,hg⟩ := (branch.2 h).2 a b
  let U (t : ℝ) := eqRaySq (northLine d v t) h a
  let V (t : ℝ) := eqPoleSq (northLine d v t) h b
  let G (t : ℝ) := eqCross (northLine d v t) h a b
  let du := registeredStarSlope d v (northEquator h) (otherEquator h a) (otherEquator h a)
  let dv := registeredStarSlope d v (northEquator h) (starPole b) (starPole b)
  let dg := registeredStarSlope d v (northEquator h) (otherEquator h a) (starPole b)
  have H (i j : Link) := registered_star_line_derivative d v branch.1.ne'
    (northEquator h) i j (branch.2 h).1.ne'
  have DU : HasDerivAt U du 0 := H _ _
  have DV : HasDerivAt V dv 0 := H _ _
  have DG : HasDerivAt G dg 0 := H _ _
  have eU : U 0=eqRaySq d h a := by simp only [U,north_line_zero]
  have eV : V 0=eqPoleSq d h b := by simp only [V,north_line_zero]
  have eG : G 0=eqCross d h a b := by simp only [G,north_line_zero]
  have u : 0<U 0 := by rw [eU]; exact hu
  have w : 0<V 0 := by rw [eV]; exact hv
  have g : 0<(G 0)^2-U 0*V 0 := by rw [eU,eV,eG]; exact hg
  have D := canonical_gram_angle_bracket (u:=U) (v:=V) (g:=G) u w g DU DV DG
  change HasDerivAt (fun t => canonicalGramTurn (U t) (V t) (G t))
    (-(1/√(eqGap d h a b))*bracket (eqRaySq d h a) (eqPoleSq d h b)
      (eqCross d h a b) du dv dg) 0
  simpa only [eU,eV,eG,eqGap] using D

def eqDefectSlope (d v : NorthLengthVariation) (h : Fin 3) : ℝ :=
  (eqAngleSlope d v h false false+eqAngleSlope d v h false true)+
    (eqAngleSlope d v h true false+eqAngleSlope d v h true true)

theorem actual_equatorial_defect_derivative (d v : NorthLengthVariation) (branch : EquatorBranchAt d)
    (h : Fin 3) :
    HasDerivAt (fun t => eqDefect (northLine d v t) h) (eqDefectSlope d v h) 0 := by
  have H := actual_equatorial_angle_derivative d v branch h
  exact ((H false false).add (H false true)).add ((H true false).add (H true true))

#print axioms actual_equatorial_star_common_open
#print axioms actual_equatorial_defect_derivative
end
end SAQG.Causal.FacetTransport
