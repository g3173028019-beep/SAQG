import Causal.NorthActionVariation

/-! The complementary actual tent stars of §12.2–12.3.  Unlike a polar
star, an equatorial star has four wedges: the two other equatorial
rays crossed with the two polar rays.  The exact reference metric is
the nonsymmetric rank-one tilt already used for the native north ring. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section

def otherEquator (h : Fin 3) (a : Bool) : Link :=
  northEquator (if a then h+2 else h+1)

def starPole (b : Bool) : Link := if b then .V else .U

def equatorialStarCell (h : Fin 3) (a b : Bool) : Bool×Fin 3 :=
  (!b,if a then h+1 else h+2)

theorem equatorial_star_cell_labels (h : Fin 3) (a b : Bool) :
    shellFace (equatorialStarCell h a b).1 (equatorialStarCell h a b).2 =
      {northEquator h,otherEquator h a,starPole b} := by
  revert h a b
  decide

def interiorStarCells (i : Link) : Finset (Bool×Fin 3) :=
  Finset.univ.filter fun f => TentVertex.shell i ∈ tentSimplex f.1 f.2

theorem equatorial_star_is_four_actual_cells (h : Fin 3) :
    interiorStarCells (northEquator h) = Finset.univ.image
      (fun q : Bool×Bool => equatorialStarCell h q.1 q.2) ∧
    (interiorStarCells (northEquator h)).card=4 := by
  revert h
  decide

theorem polar_star_is_three_actual_cells (b : Bool) :
    interiorStarCells (starPole b) =
      Finset.univ.image (fun h : Fin 3 => (!b,h)) ∧
    (interiorStarCells (starPole b)).card=3 := by
  revert b
  decide

def poleApexOf {K : Type*} [Field K] (sq : TentVertex→TentVertex→K) (i j : TentVertex) : K :=
  (sq .old i+sq .old j-sq i j)/2

/-- Wedge:gram, using the pole Schur complement directly. The product
of the two normalized pole readings is their unnormalized product/u. -/
def poleGramOf {K : Type*} [Field K] (sq : TentVertex→TentVertex→K) (i j : Link) : K :=
  poleApexOf sq (.shell i) (.shell j) -
    poleApexOf sq (.shell i) .new*poleApexOf sq .new (.shell j)/sq .old .new

def starGramOf {K : Type*} [Field K] (B : Link→Link→K) (h i j : Link) : K :=
  B i j-B i h*B h j/B h h

def registeredPoleGram (d : NorthLengthVariation) : Link→Link→ℝ :=
  poleGramOf (referenceVaried d)

def registeredStarGram (d : NorthLengthVariation) (h i j : Link) : ℝ :=
  starGramOf (registeredPoleGram d) h i j

def rationalPoleGram : Link→Link→ℚ := poleGramOf (referenceSquared ℚ)

def rationalStarGram (h i j : Link) : ℚ := starGramOf rationalPoleGram h i j

theorem registered_pole_gram_starts_at_rational (i j : Link) :
    registeredPoleGram 0 i j=(rationalPoleGram i j:ℝ) := by
  unfold registeredPoleGram rationalPoleGram poleGramOf poleApexOf
  simp only [zero_variation_is_registered_reference]
  push_cast
  rfl

theorem registered_star_gram_starts_at_rational (h i j : Link) :
    registeredStarGram 0 h i j=(rationalStarGram h i j:ℝ) := by
  unfold registeredStarGram rationalStarGram starGramOf
  push_cast
  simp only [registered_pole_gram_starts_at_rational]

def referenceEquatorHingeSq {K : Type*} [Field K] (h : Fin 3) : K :=
  if h=0 then 860091/910000 else if h=1 then 177591/227500 else 460819/910000

def referenceEquatorRaySq {K : Type*} [Field K] (h : Fin 3) : K :=
  if h=0 then 333137/860091 else if h=1 then 333137/710364 else 333137/460819

def referenceEquatorPolarRaySq {K : Type*} [Field K] (h : Fin 3) : K :=
  if h=0 then 136970/286697 else if h=1 then 87061/236788 else 11638/460819

def referenceEquatorCross {K : Type*} [Field K] (h : Fin 3) : K :=
  if h=0 then -249545/573394 else if h=1 then 49909/118394 else 149727/921638

def referenceEquatorGap {K : Type*} [Field K] (h : Fin 3) : K :=
  if h=0 then 14995/3440364 else if h=1 then 14995/2841456 else 14995/1843276

theorem reference_rational_pole_square :
    referenceSquared ℚ .old .new=91/50000 := by
  norm_num [referenceSquared,referenceMetric,referenceAlpha,obliqueReferencePoint,
    obliqueEuclidean,referenceTiltForm]

theorem reference_equatorial_hinge_squares (h : Fin 3) :
    rationalPoleGram (northEquator h) (northEquator h)=referenceEquatorHingeSq h := by
  fin_cases h <;> norm_num [rationalPoleGram,poleGramOf,poleApexOf,referenceEquatorHingeSq,
    referenceSquared,referenceMetric,referenceAlpha,obliqueReferencePoint,
    obliqueEuclidean,referenceTiltForm,northEquator]

set_option maxHeartbeats 1500000 in
theorem reference_equatorial_gram_table (h : Fin 3) (a b : Bool) :
    rationalStarGram (northEquator h) (otherEquator h a) (otherEquator h a)=
        referenceEquatorRaySq h ∧
    rationalStarGram (northEquator h) (starPole b) (starPole b)=
        referenceEquatorPolarRaySq h ∧
    rationalStarGram (northEquator h) (otherEquator h a) (starPole b)=
        (if a=b then referenceEquatorCross h else -referenceEquatorCross h) := by
  fin_cases h <;> cases a <;> cases b <;> norm_num [rationalStarGram,starGramOf,rationalPoleGram,
    poleGramOf,poleApexOf,referenceEquatorRaySq,referenceEquatorPolarRaySq,referenceEquatorCross,
    referenceSquared,referenceMetric,referenceAlpha,obliqueReferencePoint,
    obliqueEuclidean,referenceTiltForm,northEquator,otherEquator,starPole]

/-- The equality of the complementary polar reference matrices follows
from this particular projected pole reversal, not from an invariance
under swapping independent north/south length perturbations. -/
theorem reference_polar_reversal_before_projection (i : Fin 3) :
    rationalPoleGram (northEquator i) .V = -rationalPoleGram (northEquator i) .U ∧
    rationalPoleGram .V (northEquator i) = -rationalPoleGram .U (northEquator i) ∧
    rationalPoleGram .V .V = rationalPoleGram .U .U := by
  fin_cases i <;> norm_num [rationalPoleGram,poleGramOf,poleApexOf,referenceSquared,
    referenceMetric,referenceAlpha,obliqueReferencePoint,obliqueEuclidean,referenceTiltForm,northEquator]

theorem reference_south_and_north_projected_equal (i j : Fin 3) :
    rationalStarGram .V (northEquator i) (northEquator j) =
      rationalStarGram .U (northEquator i) (northEquator j) := by
  unfold rationalStarGram starGramOf
  rw [(reference_polar_reversal_before_projection i).1,
    (reference_polar_reversal_before_projection j).2.1,
    (reference_polar_reversal_before_projection i).2.2]
  ring

def eqRaySq (d : NorthLengthVariation) (h : Fin 3) (a : Bool) : ℝ :=
  registeredStarGram d (northEquator h) (otherEquator h a) (otherEquator h a)

def eqPoleSq (d : NorthLengthVariation) (h : Fin 3) (b : Bool) : ℝ :=
  registeredStarGram d (northEquator h) (starPole b) (starPole b)

def eqCross (d : NorthLengthVariation) (h : Fin 3) (a b : Bool) : ℝ :=
  registeredStarGram d (northEquator h) (otherEquator h a) (starPole b)

def eqGap (d : NorthLengthVariation) (h : Fin 3) (a b : Bool) : ℝ :=
  (eqCross d h a b)^2-eqRaySq d h a*eqPoleSq d h b

theorem reference_real_equatorial_gram (h : Fin 3) (a b : Bool) :
    eqRaySq 0 h a=referenceEquatorRaySq h ∧
    eqPoleSq 0 h b=referenceEquatorPolarRaySq h ∧
    eqCross 0 h a b=(if a=b then referenceEquatorCross h else -referenceEquatorCross h) := by
  obtain ⟨hu,hv,hg⟩ := reference_equatorial_gram_table h a b
  refine ⟨?_,?_,?_⟩
  · unfold eqRaySq
    rw [registered_star_gram_starts_at_rational,hu]
    fin_cases h <;> norm_num [referenceEquatorRaySq]
  · unfold eqPoleSq
    rw [registered_star_gram_starts_at_rational,hv]
    fin_cases h <;> norm_num [referenceEquatorPolarRaySq]
  · unfold eqCross
    rw [registered_star_gram_starts_at_rational,hg]
    fin_cases h <;> cases a <;> cases b <;> norm_num [referenceEquatorCross]

theorem reference_equatorial_gap_exact (h : Fin 3) (a b : Bool) :
    eqGap 0 h a b=referenceEquatorGap h := by
  obtain ⟨hu,hv,hg⟩ := reference_real_equatorial_gram h a b
  unfold eqGap
  rw [hu,hv,hg]
  fin_cases h <;> cases a <;> cases b <;> norm_num
    [referenceEquatorRaySq,referenceEquatorPolarRaySq,referenceEquatorCross,referenceEquatorGap]

theorem reference_equatorial_gram_strict (h : Fin 3) (a b : Bool) :
    0<eqRaySq 0 h a ∧ 0<eqPoleSq 0 h b ∧ 0<eqGap 0 h a b := by
  obtain ⟨hu,hv,_⟩ := reference_real_equatorial_gram h a b
  rw [hu,hv,reference_equatorial_gap_exact]
  fin_cases h <;> norm_num [referenceEquatorRaySq,referenceEquatorPolarRaySq,referenceEquatorGap]

theorem reference_equator_breaks_wedge_symmetry :
    eqGap 0 0 false false≠eqGap 0 1 false false ∧
      eqCross 0 0 false false<0 ∧ 0<eqCross 0 1 false false := by
  rw [reference_equatorial_gap_exact,reference_equatorial_gap_exact,
    (reference_real_equatorial_gram 0 false false).2.2,
    (reference_real_equatorial_gram 1 false false).2.2]
  norm_num [referenceEquatorGap,referenceEquatorCross]

#print axioms equatorial_star_is_four_actual_cells
#print axioms reference_equatorial_gap_exact
#print axioms reference_equator_breaks_wedge_symmetry
#print axioms reference_south_and_north_projected_equal
end
end SAQG.Causal.FacetTransport
