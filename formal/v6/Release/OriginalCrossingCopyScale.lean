import Release.OriginalCrossingFiniteBand
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Original §34 ll.9085–9110. The upper squared energy is chosen
independently of copy count; a genuine little-o estimate implies
an eventually positive spin-four band at that fixed energy. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace SAQG.Release.OriginalHardTransfer
open SAQG.Release.Crossing

def spinFourBandWithin {μ : Measure ℝ} (d : HardData μ) (S : ℝ) : ℝ :=
  ∫ a in Icc d.r S,spinFourDensity d.w a ∂μ

theorem original_crossing_copy_fixed_energy {μ : Measure ℝ}
    (d : HardData μ) (M S a₀ b₀ : ℝ) (hM : 0<M) (hb : 0<b₀)
    (hS : d.r<S) (cut : a₀/(3*b₀)≤S) (prod : b₀/M≤d.Brec) (hard : d.Ar≤a₀/M) :
    3*b₀/M-|d.remainder|≤spinFourBandWithin d S := by
  have hS0 := d.r_pos.trans hS
  have S₀ := (div_le_iff₀ (show 0<3*b₀ by positivity)).1 cut
  have hardS : d.Ar/S≤3*b₀/M := calc
    _ ≤ (a₀/M)/S := div_le_div_of_nonneg_right hard hS0.le
    _ = (a₀/S)/M := by simp only [div_eq_mul_inv]; ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hS0).2 (by simpa only [mul_comm] using S₀)) hM.le
  have B := finite_band_requirement d S hS
  unfold spinFourBandWithin
  have E : (6:ℝ)*(b₀/M)=2*(3*b₀/M) := by ring
  linarith [mul_le_mul_of_nonneg_left prod (by norm_num : (0:ℝ)≤6)]

/-- For every positive fixed tolerance b below the leading coefficient,
the literal source moment eventually exceeds that toleranced value
at the same fixed S. This is a real sequence consequence, not a
replacement of the little-o premise by a pointwise assumption. -/
theorem original_crossing_copy_eventual_spin_four {μ : Measure ℝ}
    (d : ℕ→HardData μ) (S a₀ b₀ eps : ℝ) (hb : 0<b₀) (he : 0<eps)
    (hs : ∀ᶠ n : ℕ in atTop, (d n).r<S) (cut : a₀/(3*b₀)≤S)
    (prod : ∀ᶠ n : ℕ in atTop,b₀/(n:ℝ)≤(d n).Brec) (hard : ∀ᶠ n : ℕ in atTop,(d n).Ar≤a₀/(n:ℝ))
    (rem : (fun n=>(d n).remainder) =o[atTop] (fun n : ℕ=>(1:ℝ)/(n:ℝ))) :
    ∀ᶠ n : ℕ in atTop,(3*b₀-eps)/(n:ℝ)≤spinFourBandWithin (d n) S := by
  have hN : ∀ᶠ n : ℕ in atTop,1≤n := eventually_ge_atTop 1
  have heps := rem.bound he
  filter_upwards [hN,hs,prod,hard,heps] with n hn hs hp hhard hsmall
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have H := original_crossing_copy_fixed_energy (d n) n S a₀ b₀ np hb hs cut hp hhard
  simp only [Real.norm_eq_abs,abs_of_nonneg (div_nonneg zero_le_one np.le)] at hsmall
  have E : eps*(1/(n:ℝ))=eps/(n:ℝ) := by simp [div_eq_mul_inv]
  rw [E] at hsmall
  rw [sub_div]
  linarith

theorem original_crossing_copy_cannot_escape_to_infinite_energy {μ : Measure ℝ}
    (d : ℕ→HardData μ) (S a₀ b₀ : ℝ) (hb : 0<b₀)
    (hs : ∀ᶠ n : ℕ in atTop, (d n).r<S) (cut : a₀/(3*b₀)≤S)
    (prod : ∀ᶠ n : ℕ in atTop,b₀/(n:ℝ)≤(d n).Brec) (hard : ∀ᶠ n : ℕ in atTop,(d n).Ar≤a₀/(n:ℝ))
    (rem : (fun n=>(d n).remainder) =o[atTop] (fun n : ℕ=>(1:ℝ)/(n:ℝ))) :
    ∀ᶠ n : ℕ in atTop,0<spinFourBandWithin (d n) S := by
  have hN : ∀ᶠ n : ℕ in atTop,1≤n := eventually_ge_atTop 1
  filter_upwards [hN,original_crossing_copy_eventual_spin_four d S a₀ b₀ b₀ hb hb hs cut prod hard rem] with n hn he
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  exact (div_pos (by linarith) np).trans_le he

#print axioms original_crossing_copy_fixed_energy
#print axioms original_crossing_copy_eventual_spin_four
#print axioms original_crossing_copy_cannot_escape_to_infinite_energy
end SAQG.Release.OriginalHardTransfer
