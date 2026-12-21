import Transport9
import Uniform9Template
open Matrix Filter Set
open scoped BigOperators Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 2800
set_option autoImplicit false
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

open S09 (Launch)
attribute [local irreducible] movingLaboratory movingU movingInv
variable {p : ChartParameters}
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
open SAQG.Quantum.MaterialRankClosure (nativeLeadingMatrix)

/-- The optical hypothesis fixes the two components from the quiet
angular fields. Neither a measured determinant nor an empirical
lower bound on the harmonic minor is supplied here. -/
def AngularRead (p : ChartParameters) (f : ℝ → Frame p) : Prop :=
  ∀ y, (f y).c₁ = actualHarmonicPhysicalC₁ (rankRef p y) ∧
       (f y).c₂ = actualHarmonicPhysicalC₂ (rankRef p y)

theorem geometry_minor (f : ℝ → Frame p) (y : ℝ)
    (h : SourceRange (rankRef p y)) (hs : 0 < p.S0)
    (read : AngularRead p f) :
    0 < 7/15-Real.sqrt 3/16 ∧
    7/15-Real.sqrt 3/16 ≤ sourceLeadingHarmonicMinor 2 (f y).c₁ (f y).c₂ y := by
  have h0 := original_actual_H0_angular_leading_rank_margin (rankRef p y) h hs 1 0 one_ne_zero
  have h1 := h0.2
  change 7/15-Real.sqrt 3/16 ≤ -(nativeLeadingMatrix 1
    (actualHarmonicPhysicalC₁ (rankRef p y)) (actualHarmonicPhysicalC₂ (rankRef p y)) 0 y).det at h1
  rw [←(read y).1, ←(read y).2, actual_harmonic_source_leading_matrix_is_polynomial _ _ _ _ _ one_ne_zero,
    S09.Launch.leading_second,original_source_leading_minor_exact _ _ _ _ _ (by norm_num),neg_neg] at h1
  exact ⟨h0.1,h1⟩

theorem limit_strict (f : ℝ → Frame p) (ζ y : ℝ)
    (h : SourceRange (rankRef p y)) (hs : 0 < p.S0)
    (hη : 0 < p.η) (hnz : ζ ≠ 0)
    (read : AngularRead p f)
    (small : |p.S0 * ζ| < 7/15-Real.sqrt 3/16) :
    0 < (ringLimit f ζ y).det ∧ intervalSq p.S0 (ringLimit f ζ y) < 0 := by
  have d := geometry_minor f y h hs read
  let D := sourceLeadingHarmonicMinor ((2:ℕ):ℝ) (f y).c₁ (f y).c₂ y
  have d0 : 0 < D := by simpa only [D,Nat.cast_ofNat] using d.1.trans_le d.2
  have dm : |p.S0*ζ| < D := by simpa only [D,Nat.cast_ofNat] using small.trans_le d.2
  have hr := r_pos p h.apos h.bpos hη h.mix
  constructor
  · rw [ringLimit,limitMatrix,det_expected]
    change 0 < r p ^ 2 * (ζ / D)^2
    positivity
  · change -1+(0:ℝ)^2+0^2+p.S0^2*(ζ/D)^2 < 0
    rw [← mul_pow]
    have w : |p.S0*(ζ / D)| < 1 := by
      rw [←mul_div_assoc,abs_div,abs_of_pos d0,div_lt_one d0]
      exact dm
    obtain ⟨lo,hi⟩ := abs_lt.mp w
    nlinarith [mul_pos (sub_pos.mpr hi) (sub_pos.mpr lo)]

#print axioms geometry_minor
#print axioms limit_strict
end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
