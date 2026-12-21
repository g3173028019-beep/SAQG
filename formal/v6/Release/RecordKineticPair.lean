import Release.HilbertRelease
import Mathlib.MeasureTheory.Function.L2Space

/-! The manuscript's real two incident channels in the kinetic norm, taken
together, have one and the same overlap with the record. -/
namespace SAQG.Release.RecordKineticPair
open MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section

variable {Y G : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G]

def exposure (v g : G×G) : ℂ := inner ℂ v.1 g.1+inner ℂ v.2 g.2
def b0 (v : G×G) : ℝ := ‖v.1‖^2+‖v.2‖^2
def bare (x : Y×(G×G)) : ℝ := ‖x.1‖^2+b0 x.2
def kinetic (χ : ℝ) (v : G×G) (x : Y×(G×G)) : ℝ :=
  bare x-χ*‖exposure v x.2‖^2

theorem exposure_sq_le (v g : G×G) : ‖exposure v g‖^2 ≤ b0 v*b0 g := by
  have h₁ : ‖inner ℂ v.1 g.1‖ ≤ ‖v.1‖*‖g.1‖ := norm_inner_le_norm _ _
  have h₂ : ‖inner ℂ v.2 g.2‖ ≤ ‖v.2‖*‖g.2‖ := norm_inner_le_norm _ _
  have h : ‖exposure v g‖ ≤ ‖v.1‖*‖g.1‖+‖v.2‖*‖g.2‖ :=
    (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  exact hs.trans (by
    unfold b0
    nlinarith [sq_nonneg (‖v.1‖*‖g.2‖-‖v.2‖*‖g.1‖)])

theorem kinetic_two_channels_equiv (χ : ℝ) (hχ : 0≤χ) (v : G×G) (x : Y×(G×G)) :
    (1-χ*b0 v)*bare x ≤ kinetic χ v x ∧ kinetic χ v x ≤ bare x := by
  unfold kinetic bare
  have huv := mul_le_mul_of_nonneg_left (exposure_sq_le v x.2) hχ
  have hv : 0≤b0 v := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hA := mul_nonneg (mul_nonneg hχ hv) (sq_nonneg ‖x.1‖)
  have hB := mul_nonneg hχ (sq_nonneg ‖exposure v x.2‖)
  constructor <;> nlinarith

theorem kinetic_two_channels_positive (χ : ℝ) (hχ : 0≤χ) (v : G×G)
    (hκ : 0<1-χ*b0 v) (x : Y×(G×G)) (hx : x≠0) : 0<kinetic χ v x := by
  apply (mul_pos hκ _).trans_le (kinetic_two_channels_equiv χ hχ v x).1
  unfold bare b0
  by_contra! h
  have hy : ‖x.1‖=0 := by nlinarith [sq_nonneg ‖x.1‖,sq_nonneg ‖x.2.1‖,sq_nonneg ‖x.2.2‖,norm_nonneg x.1]
  have h₁ : ‖x.2.1‖=0 := by nlinarith [sq_nonneg ‖x.1‖,sq_nonneg ‖x.2.1‖,sq_nonneg ‖x.2.2‖,norm_nonneg x.2.1]
  have h₂ : ‖x.2.2‖=0 := by nlinarith [sq_nonneg ‖x.1‖,sq_nonneg ‖x.2.1‖,sq_nonneg ‖x.2.2‖,norm_nonneg x.2.2]
  exact hx (Prod.ext (norm_eq_zero.mp hy) (Prod.ext (norm_eq_zero.mp h₁) (norm_eq_zero.mp h₂)))

#print axioms exposure_sq_le
#print axioms kinetic_two_channels_equiv
#print axioms kinetic_two_channels_positive
end
end SAQG.Release.RecordKineticPair
