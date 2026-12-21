import Dynamics.Section16PoleOnset
import Dynamics.Section16Reciprocal
import Release.MeasuredFirstBranch

/-! Original three:upper, three:ends and three:average. The actual
finite rank-one supported matter data specify the same three cuts.
The pair comparison is pointwise on the actual positive-energy lower
lip, not merely equality with an arbitrary a.e. chosen density. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Release SAQG.Release.MeasuredFirstBranch
open SAQG.Release.FirstBandRelease SAQG.Release.MeasuredAllTimelike
open SAQG.Release.MeasuredTimelike SAQG.Release.FirstBandIsolation
open SAQG.Release.ReleasedAnalyticIdentity SAQG.Release.ReleasedOpenBand
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedChart SAQG.Full.Dynamics.LowestLoadedRatio
open Section16PoleOnset Section16LoadedPoles
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 980000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def firstWindowUpper (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b : ℝ) (hx : 0≤x) : ℝ :=
  min (min (4*lowest S (x+min a b))
    ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2))
    (4*((S.T 0)⁻¹+x))

theorem first_window_literal_four_edges (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b : ℝ) (hx : 0≤x) (ha : 0<a) (hb : 0<b) :
    firstWindowUpper S B x a b hx =
      min (4*lowest S (x+a)) (min (4*lowest S (x+b)) (min (4*((S.T 0)⁻¹+x))
       ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2))) := by
  have E : 4*lowest S (x+min a b) = min (4*lowest S (x+a)) (4*lowest S (x+b)) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,min_eq_left]
      exact mul_le_mul_of_nonneg_left (lowest_monotone S (by positivity) (by linarith)) (by norm_num)
    · rw [min_eq_right h,min_eq_right]
      exact mul_le_mul_of_nonneg_left (lowest_monotone S (by positivity) (by linarith)) (by norm_num)
  unfold firstWindowUpper
  rw [E]
  ac_rfl

theorem actual_first_comparison_window_nonempty (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b : ℝ) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    4*lowest S x < firstWindowUpper S B x a b hx := by
  have F := actual_pole_edge_strict S B x hx (hv B.second)
  exact lt_min (physical_first_window_nonempty S B x a b hx ha hb hv hDist) (F.1.trans_lt F.2)

private theorem positive_pair_edge_le_heavy (m v : ℝ) (M : m≤v) (V : 0≤v) :
    (Real.sqrt m+Real.sqrt v)^2≤4*v := by
  have R := Real.sqrt_le_sqrt M
  have Q : Real.sqrt m+Real.sqrt v≤Real.sqrt v+Real.sqrt v := by linarith
  calc
    _ ≤ (Real.sqrt v+Real.sqrt v)^2 := pow_le_pow_left₀ (by positivity) Q 2
    _ = _ := by nlinarith only [Real.sq_sqrt V]

theorem actual_compliance_dark_poles_bright_in_window (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ s : ℝ) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2)
    (T : s ∈ Ioo (4*lowest S x) (firstWindowUpper S B x a b hx)) :
    (∫ r, ∫ y, Section16Reciprocal.lowerLipStrength s (y+x+r.1+r.2)
        ∂(guideCDF S.dynamics δ D (S.dynamics_gap δ G)).measure
      ∂exposureMeasure a b)=0 ∧
    poleTraceDensity S M x a b hx ha.le hb.le s = M*phi s (lowest S x) := by
  have m := firstIndex_min S x hx (secondIndex S B x hx)
  have sP : 0<s := by
    have L : 0<lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
    linarith [T.1]
  have U := T.2
  rw [first_window_literal_four_edges S B x a b hx ha hb] at U
  have U₁ := (lt_min_iff.1 U).1
  have U₂ := (lt_min_iff.1 (lt_min_iff.1 U).2).1
  have W := lt_min_iff.1 (lt_min_iff.1 (lt_min_iff.1 U).2).2
  refine ⟨Section16Reciprocal.compliance_no_absorption_below_its_edge S x a b δ s D G W.1.le,?_⟩
  let j₂ := secondIndex S B x hx
  let j₁ := firstIndex S x hx
  have E₂ : (Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass j₂))^2
      ≤ 4*(loadedPort S x hx).mass j₂ :=
    positive_pair_edge_le_heavy _ _ ((lowest_eq S x hx).le.trans m) ((loadedPort S x hx).positive j₂).le
  have H₁ : traceWeight S x hx s=phi s (lowest S x) := by
    unfold traceWeight
    rw [Finset.sum_eq_single j₁, lowest_eq S x hx]
    · intro i _ I
      apply phi_zero _ _ sP
      exact (W.2.le.trans E₂).trans
        (mul_le_mul_of_nonneg_left ((secondIndex_spec S B x hx).2 i I) (by norm_num))
    · simp
  unfold poleTraceDensity
  rw [H₁,traceWeight_below _ (x+a) _ _ sP U₁.le,
    traceWeight_below _ (x+b) _ _ sP U₂.le]
  rw [traceWeight_below _ (x+a+b) _ _ sP
    (U₁.le.trans (mul_le_mul_of_nonneg_left
      (lowest_monotone S (show 0≤x+a by positivity) (by linarith)) (by norm_num)))]
  ring

/-- The actual non-signed lowest contact chart; no population at a
higher threshold is taken into this first-window representative. -/
def firstPairRatio (S : SpectralPort ι) (B : BaseFirstTwo S) (x h : ℝ) : ℝ :=
  regularRatio S B.first (lowest S x+h) (lowest S x)

#print axioms first_window_literal_four_edges
#print axioms actual_first_comparison_window_nonempty
#print axioms actual_compliance_dark_poles_bright_in_window

end
end SAQG.Full.Dynamics.Section31
