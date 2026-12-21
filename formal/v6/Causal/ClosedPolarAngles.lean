import Causal.DoubleHingeProjection
import Causal.NorthReferenceFlat

/-! Both actual three-cell polar stars on the same eleven-length domain.
The static reflection relation is used only at the developed reference.
Angles and velocities away from it use the original south or north
link labels, not a reflected copy of another branch. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section

def polarIn (k : Fin 3) : Link := northEquator (k+1)
def polarOut (k : Fin 3) : Link := northEquator (k+2)

def polarRayU (d : NorthLengthVariation) (b : Bool) (k : Fin 3) : ℝ :=
  registeredStarGram d (starPole b) (polarIn k) (polarIn k)
def polarRayV (d : NorthLengthVariation) (b : Bool) (k : Fin 3) : ℝ :=
  registeredStarGram d (starPole b) (polarOut k) (polarOut k)
def polarCross (d : NorthLengthVariation) (b : Bool) (k : Fin 3) : ℝ :=
  registeredStarGram d (starPole b) (polarIn k) (polarOut k)
def polarGap (d : NorthLengthVariation) (b : Bool) (k : Fin 3) : ℝ :=
  (polarCross d b k)^2-polarRayU d b k*polarRayV d b k

def polarTurn (d : NorthLengthVariation) (b : Bool) (k : Fin 3) : ℝ :=
  canonicalGramTurn (polarRayU d b k) (polarRayV d b k) (polarCross d b k)
def polarDefect (d : NorthLengthVariation) (b : Bool) : ℝ :=
  polarTurn d b 0+polarTurn d b 1+polarTurn d b 2

def polarAngleSlope (d v : NorthLengthVariation) (b : Bool) (k : Fin 3) : ℝ :=
  let dG := registeredStarSlope d v (starPole b);
  -(1/√(polarGap d b k))*bracket (polarRayU d b k) (polarRayV d b k) (polarCross d b k)
    (dG (polarIn k) (polarIn k)) (dG (polarOut k) (polarOut k)) (dG (polarIn k) (polarOut k))
def polarDefectSlope (d v : NorthLengthVariation) (b : Bool) : ℝ :=
  polarAngleSlope d v b 0+polarAngleSlope d v b 1+polarAngleSlope d v b 2

abbrev PolarBranchAt (d : NorthLengthVariation) : Prop :=
  ∀ b, 0<registeredPoleGram d (starPole b) (starPole b) ∧
    ∀ k, 0<polarRayU d b k ∧ 0<polarRayV d b k ∧ 0<polarGap d b k

theorem reference_polar_projected_hinge_positive (b : Bool) :
    0<registeredPoleGram 0 (starPole b) (starPole b) := by
  rw [registered_pole_gram_starts_at_rational]
  cases b <;> norm_num [starPole,rationalPoleGram,poleGramOf,poleApexOf,referenceSquared,referenceMetric,
    referenceAlpha,obliqueReferencePoint,obliqueEuclidean,referenceTiltForm]

theorem actual_polar_reference_gram_matches_north (b : Bool) (i j : Fin 3) :
    registeredStarGram 0 (starPole b) (northEquator i) (northEquator j) =
      northProjection 0 (.shell (northEquator i)) (.shell (northEquator j)) := by
  have N : registeredStarGram 0 .U (northEquator i) (northEquator j) = _ :=
    two_hinge_projections_agree 0 .U _ _ ref_pole_positive.ne'
      (reference_polar_projected_hinge_positive false).ne'
  cases b
  · exact N
  · change registeredStarGram 0 .V (northEquator i) (northEquator j) = _
    rw [registered_star_gram_starts_at_rational,reference_south_and_north_projected_equal,
      ← registered_star_gram_starts_at_rational]
    exact N

theorem actual_polar_reference_gram_strict : PolarBranchAt (0 : NorthLengthVariation) := by
  intro b
  refine ⟨reference_polar_projected_hinge_positive b,fun k => ?_⟩
  have H := north_gram_strict 0 reference_native_branch k
  unfold polarGap polarRayU polarRayV polarCross polarIn polarOut
  simp only [actual_polar_reference_gram_matches_north]
  change 0<northU 0 k ∧ 0<northV 0 k ∧ 0<(northCross 0 k)^2-northU 0 k*northV 0 k
  rw [H.2.2]
  exact ⟨H.1,H.2.1,pow_pos (native_order_is_positive 0 reference_native_branch k) _⟩

theorem actual_polar_reference_defect_zero (b : Bool) : polarDefect 0 b=0 := by
  have E (k : Fin 3) : polarTurn 0 b k=northLengthTurn 0 k := by
    unfold polarTurn polarRayU polarRayV polarCross polarIn polarOut
    simp only [actual_polar_reference_gram_matches_north]
    rfl
  unfold polarDefect
  rw [E,E,E]
  exact north_reference_defect_zero

theorem north_polar_turn_matches_measured (d : NorthLengthVariation) (P : PolarBranchAt d)
    (L : referenceVaried d .old .new≠0) (H : NativeBranchAt d) (k : Fin 3) :
    polarTurn d false k = -inBeta d k := by
  have E (i j : Link) : registeredStarGram d .U i j=northProjection d (.shell i) (.shell j) :=
    two_hinge_projections_agree d .U i j L (P false).1.ne'
  have p : polarTurn d false k = northLengthTurn d k := by
    change canonicalGramTurn (registeredStarGram d .U (polarIn k) (polarIn k))
      (registeredStarGram d .U (polarOut k) (polarOut k))
      (registeredStarGram d .U (polarIn k) (polarOut k)) = _
    rw [E,E,E]
    rfl
  exact p.trans (north_length_turn_is_native d H k)

theorem actual_polar_branch_eventually_open : ∀ᶠ d : NorthLengthVariation in 𝓝 0, PolarBranchAt d := by
  refine Filter.eventually_all.2 fun b => ?_
  have gp := ref_pole_positive
  have hp := reference_polar_projected_hinge_positive b
  refine Filter.Eventually.and
    ((registered_pole_gram_smooth 1 0 gp.ne' _ _).continuousAt.eventually (eventually_gt_nhds hp)) ?_
  refine Filter.eventually_all.2 fun k => ?_
  obtain ⟨hu,hv,hg⟩ := (actual_polar_reference_gram_strict b).2 k
  have U : ContinuousAt (fun d => polarRayU d b k) 0 :=
    (registered_star_gram_smooth 1 0 gp.ne' _ hp.ne' _ _).continuousAt
  have V : ContinuousAt (fun d => polarRayV d b k) 0 :=
    (registered_star_gram_smooth 1 0 gp.ne' _ hp.ne' _ _).continuousAt
  have C : ContinuousAt (fun d => polarCross d b k) 0 :=
    (registered_star_gram_smooth 1 0 gp.ne' _ hp.ne' _ _).continuousAt
  have D : ContinuousAt (fun d => polarGap d b k) 0 := (C.pow 2).sub (U.mul V)
  exact (U.eventually (eventually_gt_nhds hu)).and
    ((V.eventually (eventually_gt_nhds hv)).and (D.eventually (eventually_gt_nhds hg)))

set_option maxHeartbeats 800000 in
theorem actual_polar_angle_derivative (d v : NorthLengthVariation) (P : PolarBranchAt d)
    (L : referenceVaried d .old .new≠0) (b : Bool) (k : Fin 3) :
    HasDerivAt (fun t => polarTurn (northLine d v t) b k) (polarAngleSlope d v b k) 0 := by
  let U (t : ℝ) := polarRayU (northLine d v t) b k
  let V (t : ℝ) := polarRayV (northLine d v t) b k
  let G (t : ℝ) := polarCross (northLine d v t) b k
  let du := registeredStarSlope d v (starPole b) (polarIn k) (polarIn k)
  let dv := registeredStarSlope d v (starPole b) (polarOut k) (polarOut k)
  let dg := registeredStarSlope d v (starPole b) (polarIn k) (polarOut k)
  have H (i j : Link) := registered_star_line_derivative d v L (starPole b) i j (P b).1.ne'
  have DU : HasDerivAt U du 0 := H _ _
  have DV : HasDerivAt V dv 0 := H _ _
  have DG : HasDerivAt G dg 0 := H _ _
  have eU : U 0=polarRayU d b k := by simp only [U,north_line_zero]
  have eV : V 0=polarRayV d b k := by simp only [V,north_line_zero]
  have eG : G 0=polarCross d b k := by simp only [G,north_line_zero]
  obtain ⟨hu,hv,hg⟩ := (P b).2 k
  have u : 0<U 0 := by rw [eU]; exact hu
  have w : 0<V 0 := by rw [eV]; exact hv
  have g : 0<(G 0)^2-U 0*V 0 := by rw [eU,eV,eG]; exact hg
  have D := canonical_gram_angle_bracket (u:=U) (v:=V) (g:=G) u w g DU DV DG
  change HasDerivAt (fun t => canonicalGramTurn (U t) (V t) (G t))
    (-(1/√(polarGap d b k))*bracket (polarRayU d b k) (polarRayV d b k)
      (polarCross d b k) du dv dg) 0
  simpa only [eU,eV,eG,polarGap] using D

theorem actual_polar_defect_derivative (d v : NorthLengthVariation) (P : PolarBranchAt d)
    (L : referenceVaried d .old .new≠0) (b : Bool) :
    HasDerivAt (fun t => polarDefect (northLine d v t) b) (polarDefectSlope d v b) 0 := by
  have H := actual_polar_angle_derivative d v P L b
  exact ((H 0).add (H 1)).add (H 2)

#print axioms actual_polar_reference_defect_zero
#print axioms north_polar_turn_matches_measured
#print axioms actual_polar_defect_derivative
end
end SAQG.Causal.FacetTransport
