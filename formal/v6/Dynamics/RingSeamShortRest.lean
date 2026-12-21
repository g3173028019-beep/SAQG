import Dynamics.RingSeamMinimum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Asymptotics.Defs

/-! Original short-circle rest-density asymptotic in len:limits. The
large axial momentum bound is obtained from the actual loaded heat
exposure and then summed on the literal discrete periodic modes. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics
set_option maxHeartbeats 700000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem gamma_axial (k : ℝ) (hk : k ≠ 0) :
    (∫ t, Real.sqrt t*Real.exp (-(k^2*t)) ∂ringTime) =
      Real.Gamma (3/2)/|k|^3 := by
  have hk2 := sq_pos_of_ne_zero hk
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(3/2:ℝ)) (r:=k^2) (by norm_num) hk2
  rw [show (3/2:ℝ)-1=1/2 by norm_num] at h
  simp_rw [← Real.sqrt_eq_rpow] at h
  rw [one_div,Real.inv_rpow hk2.le] at h
  have hP : (k^2)^(3/2:ℝ) = |k|^3 := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hk2,Real.rpow_one,
      ← Real.sqrt_eq_rpow,Real.sqrt_sq_eq_abs,← sq_abs k]
    ring
  change (∫ t in Ioi (0:ℝ), Real.sqrt t*Real.exp (-(k^2*t))) = _
  rw [h,hP]
  ring

def axialShortConstant (a b : ℝ) : ℝ :=
  (4*Real.sqrt Real.pi)⁻¹*((a*b)*Real.Gamma (3/2))

theorem original_axial_mode_cubic_bound (S : SpectralPort ι)
    (x a b δ k : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hk : k ≠ 0) :
    0 ≤ axialSqrtMode S x a b k ∧
      axialSqrtMode S x a b k ≤ axialShortConstant a b / |k|^3 := by
  refine ⟨(loaded_axialSqrtMode_positive S x a b k δ hx ha hb hd hg).le,?_⟩
  have hk2 := sq_pos_of_ne_zero hk
  have hgI := scaledGamma_integrable (3/2) (k^2) (by norm_num) hk2
  rw [show (3/2:ℝ)-1=1/2 by norm_num] at hgI
  simp_rw [← Real.sqrt_eq_rpow] at hgI
  have hB : Integrable (fun t => (a*b)*(Real.sqrt t*Real.exp (-(k^2*t)))) ringTime :=
    hgI.const_mul _
  have hBnd : ∀ᵐ t ∂ringTime, 0 ≤ axialModeBody S x a b k t ∧
      axialModeBody S x a b k t ≤ (a*b)*(Real.sqrt t*Real.exp (-(k^2*t))) := by
    filter_upwards [ringTime_ae] with t ht
    have hH := axialHeat_bounds S x a b δ t ha hb ht.le hg
    have hE : Real.exp (-δ*t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hd.le ht.le])
    have hB : axialHeat S x a b t ≤ a*b :=
      hH.2.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (mul_nonneg ha.le hb.le))
    unfold axialModeBody
    rw [show -t*k^2=-(k^2*t) by ring]
    refine ⟨by positivity [hH.1],?_⟩
    calc
      _ ≤ (Real.sqrt t*(a*b))*Real.exp (-(k^2*t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      _ = _ := by ring
  have hI : Integrable (axialModeBody S x a b k) ringTime := by
    have hm : Measurable (axialModeBody S x a b k) := by
      have hh := axialHeat_measurable S x a b
      unfold axialModeBody
      fun_prop
    exact hB.mono' hm.aestronglyMeasurable (hBnd.mono fun t ht => by rw [Real.norm_of_nonneg ht.1]; exact ht.2)
  have h := integral_mono_ae hI hB (hBnd.mono fun t ht => ht.2)
  rw [integral_const_mul,gamma_axial k hk] at h
  rw [axialSqrtMode_heat S x a b k δ hx ha.le hb.le hg,axialShortConstant]
  calc
    _ ≤ (4*Real.sqrt Real.pi)⁻¹*((a*b)*(Real.Gamma (3/2)/|k|^3)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

def axialPeriodicTailConstant (a b : ℝ) : ℝ :=
    (axialShortConstant a b/(2*Real.pi)^3)*∑' n : ℤ, (|(n:ℝ)|^3)⁻¹

private theorem inv_cubic_abs_summable :
    Summable (fun n : ℤ => (|(n:ℝ)|^3)⁻¹) := by
  convert Real.summable_abs_int_rpow (b:=3) (by norm_num) using 1
  funext n
  rw [Real.rpow_neg (abs_nonneg _)]
  have h : |(n:ℝ)|^(3:ℝ) = |(n:ℝ)|^(3:ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast |(n:ℝ)| 3
  rw [h]

theorem original_periodic_short_remainder (S : SpectralPort ι)
    (x a b δ l : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hl : 0 < l) :
    let P := loadedAxialHeat S x a b δ ha hb hd hg
    ringImageEnergy P 0 l - axialSqrtMode S x a b 0/l ≤ axialPeriodicTailConstant a b*l^2 := by
  intro P
  let g := fun n : ℤ => l⁻¹*axialSqrtMode S x a b (periodicAxialMomentum l n)
  let C := axialShortConstant a b/(2*Real.pi)^3
  have H : HasSum g (ringImageEnergy P 0 l) := periodic_loaded_square_root_hasSum S x a b δ l hx ha hb hd hg hl
  have hs := H.summable
  have hz : g 0 = axialSqrtMode S x a b 0/l := by simp [g,periodicAxialMomentum,div_eq_mul_inv,mul_comm]
  have hn (n : ℤ) : (if n=0 then 0 else g n) ≤ (C*l^2)*(|(n:ℝ)|^3)⁻¹ := by
    by_cases hn : n=0
    · simp [hn]
    rw [ite_eq_right hn]
    have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    have hkl : periodicAxialMomentum l n ≠ 0 := by
      unfold periodicAxialMomentum
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hnR) hl.ne'
    have h := (original_axial_mode_cubic_bound S x a b δ _ hx ha hb hd hg hkl).2
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hl.le)).trans_eq ?_
    unfold periodicAxialMomentum C
    rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)*Real.pi),abs_of_pos hl]
    field_simp [hl.ne',Real.pi_ne_zero,(abs_ne_zero.2 hnR)]
  have hg₀ (n : ℤ) : 0 ≤ g n :=
    mul_nonneg (inv_nonneg.2 hl.le) (loaded_axialSqrtMode_positive S x a b _ δ hx ha hb hd hg).le
  have hs0 : Summable (fun n : ℤ => if n=0 then 0 else g n) := by
    refine hs.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    · split_ifs <;> simp [hg₀]
    · split_ifs <;> simp [hg₀]
  have hh := hs0.tsum_le_tsum hn (inv_cubic_abs_summable.mul_left (C*l^2))
  rw [tsum_mul_left] at hh
  rw [← H.tsum_eq,hs.tsum_eq_add_tsum_ite (0:ℤ),hz,add_sub_cancel_left]
  refine hh.trans_eq ?_
  unfold axialPeriodicTailConstant C
  ring

/-- Exact short-circle zero-mode coefficient and a uniform quadratic
remainder bound, stated on the original positive loaded quartet. -/
theorem original_seam_short_rest_quadratic (S : SpectralPort ι)
    (x a b δ l : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hl : 0 < l) :
    let P := loadedAxialHeat S x a b δ ha hb hd hg
    0 ≤ seamMeanDensity P l-axialSqrtMode S x a b 0/(4*l) ∧
    seamMeanDensity P l-axialSqrtMode S x a b 0/(4*l) ≤ (6*axialPeriodicTailConstant a b)*l^2 := by
  intro P
  let j := axialSqrtMode S x a b 0
  have hL := loaded_seam_short_lower_bound S x a b δ l hx ha hb hd hg hl
  refine ⟨sub_nonneg.2 hL,?_⟩
  have hP₂ := original_periodic_short_remainder S x a b δ (2*l) hx ha hb hd hg (by positivity)
  have hP₁ : j/l ≤ ringImageEnergy P 0 l := by
    have H := periodic_loaded_square_root_hasSum S x a b δ l hx ha hb hd hg hl
    have h := H.summable.le_tsum (0:ℤ) (fun n _ => mul_nonneg (inv_nonneg.2 hl.le)
      (loaded_axialSqrtMode_positive S x a b _ δ hx ha hb hd hg).le)
    rw [H.tsum_eq] at h
    simpa [P,j,periodicAxialMomentum,div_eq_mul_inv,mul_comm] using h
  have h₂ : ringImageEnergy P 0 (2*l) - j/(2*l) ≤ axialPeriodicTailConstant a b*(2*l)^2 := hP₂
  unfold seamMeanDensity
  rw [ring_antiperiodic_image_doubling P l hl]
  change (ringImageEnergy P 0 l+3*(2*ringImageEnergy P 0 (2*l)-ringImageEnergy P 0 l))/4-
    j/(4*l) ≤ _
  have ha' : j/(2*l) = (j/l)/2 := by ring
  have hb' : j/(4*l) = (j/l)/4 := by ring
  rw [ha'] at h₂
  rw [hb']
  nlinarith only [hP₁,h₂]

theorem original_seam_short_rest_bigO (S : SpectralPort ι)
    (x a b δ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    let P := loadedAxialHeat S x a b δ ha hb hd hg
    (fun l => seamMeanDensity P l-axialSqrtMode S x a b 0/(4*l)) =O[𝓝[>] (0:ℝ)] (fun l => l^2) := by
  intro P
  apply Asymptotics.IsBigO.of_bound (6*axialPeriodicTailConstant a b)
  filter_upwards [self_mem_nhdsWithin] with l (hl : 0 < l)
  obtain ⟨h₁,h₂⟩ := original_seam_short_rest_quadratic S x a b δ l hx ha hb hd hg hl
  rw [Real.norm_of_nonneg h₁,Real.norm_of_nonneg (sq_nonneg l)]
  exact h₂

#print axioms original_axial_mode_cubic_bound
#print axioms original_seam_short_rest_quadratic
#print axioms original_seam_short_rest_bigO
end SAQG.Full.Dynamics
