import Release.Crossing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-! Part V: angular derivative and common-spoke positivity. All integrals use
the normalized solid-angle marginal dx/2. Real-valued axial profiles are
treated directly; complex profiles use the sum of the same result on the
real and imaginary components. -/
namespace SAQG.Release.Angular
open MeasureTheory Set
open scoped Interval
open Crossing

/-- The true signed hard moment before singling out spin four. -/
noncomputable def signedAngular (w : ResolvedWeights) (a : ℝ) : ℝ :=
  (∑' j : ℕ, (j : ℝ)*((j:ℝ)+1)*w.C j a) +
  (∑' j : ℕ, ((j:ℝ)*((j:ℝ)+1)-21)*w.D j a)

theorem signedAngular_split (w : ResolvedWeights) (a : ℝ)
    (h : Summable fun j : ℕ => ((j:ℝ)*((j:ℝ)+1)-21)*w.D j a) :
    signedAngular w a = posAngular w a - w.D 4 a := by
  let f := fun j : ℕ => ((j:ℝ)*((j:ℝ)+1)-21)*w.D j a
  have htail := h.sum_add_tsum_nat_add 5
  have hfirst : ∑ j ∈ Finset.range 5, f j = -(w.D 4 a) := by
    have h0 := w.oppositeMin 0 a (by decide)
    have h1 := w.oppositeMin 1 a (by decide)
    have h2 := w.oppositeMin 2 a (by decide)
    have h3 := w.oppositeMin 3 a (by decide)
    norm_num [f, Finset.sum_range_succ, h0, h1, h2, h3]
  rw [hfirst] at htail
  have hh : (∑' j : ℕ, f (j+5)) =
      ∑' j : ℕ, (((j:ℝ)+5)*((j:ℝ)+6)-21)*w.D (j+5) a := by
    congr 1
    ext j
    simp only [f, Nat.cast_add, Nat.cast_ofNat]
    ring
  change -w.D 4 a + (∑' j, f (j+5)) = ∑' j, f j at htail
  rw [hh] at htail
  unfold signedAngular posAngular
  change _ + (∑' j, f j) = _
  linarith

/-- Once the full reduced function is even at s=0, its actual transfer
derivative at zero vanishes, rather than the derivative of a subtracted
part with the light remainder dropped. -/
theorem crossing_even_derivative (f : ℝ → ℝ) (d : ℝ)
    (hDeriv : HasDerivAt f d 0) (hEven : ∀ x, f (-x) = f x) : d = 0 := by
  have hn : HasDerivAt (fun x : ℝ => -x) (-1) 0 := by
    exact (hasDerivAt_id (0:ℝ)).neg
  have h0 : HasDerivAt f d ((fun x : ℝ => -x) (0:ℝ)) := by
    simpa only [neg_zero] using hDeriv
  have hd : HasDerivAt f (-d) 0 := by
    simpa only [Function.comp_def, hEven, neg_zero, mul_neg, mul_one] using
      h0.comp (0:ℝ) hn
  linarith [hDeriv.unique hd]

/-- The finite-energy bound can consume the native signed spin moment,
not a premise already written with the negative branch isolated. -/
theorem finite_band_from_signed_integral {μ : Measure ℝ} (w : ResolvedWeights)
    (r s : ℝ) (hr : 0 < r) (hs : r < s) (band : Set ℝ)
    (hbm : MeasurableSet band) (hbs : band ⊆ Ici r) (ε : ℝ)
    (hOpp : ∀ a, Summable fun j : ℕ => ((j:ℝ)*((j:ℝ)+1)-21)*w.D j a)
    (hPos : IntegrableOn (positiveDensity w) (Ici r) μ)
    (hFour : IntegrableOn (spinFourDensity w) (Ici r) μ)
    (hHard : IntegrableOn (totalHardDensity w) (Ici r) μ)
    (hProd : IntegrableOn (recordDensity w band) (Ici r) μ)
    (hNull : (∫ a in Ici r, signedAngular w a / massDen 6 a ∂μ) = ε) :
    (∫ a in Icc r s, spinFourDensity w a ∂μ) ≥
      6*(∫ a in Ici r, recordDensity w band a ∂μ) - |ε| -
        (∫ a in Ici r, totalHardDensity w a ∂μ)/s := by
  have hi : (∫ a in Ici r, positiveDensity w a ∂μ) -
      (∫ a in Ici r, spinFourDensity w a ∂μ) = ε := by
    rw [← integral_sub hPos hFour, ← hNull]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun a => by
      change posAngular w a / massDen 6 a - w.D 4 a / massDen 6 a = _
      change _ = signedAngular w a / massDen 6 a
      rw [signedAngular_split w a (hOpp a), sub_div])
  exact finite_band_requirement ⟨w,r,hr,band,hbm,hbs,ε,hPos,hFour,hHard,hProd,hi⟩ s hs

noncomputable def response (r x h j : ℝ) : ℝ :=
  ((1+r^2)*(1-x^2)*j^2 + (16*r^2/(1-x^2)-21*r^2)*h^2)/2

noncomputable def squareResponse (r ν x h j : ℝ) : ℝ :=
  (1+r^2)*(1-x^2)*(j+ν*x/(1-x^2)*h)^2/2

noncomputable def boundaryIntegrand (ν r x h j : ℝ) : ℝ :=
  ((1+r^2)*ν)*(h^2+2*x*h*j)/2

noncomputable def angularDeficit (r ν : ℝ) : ℝ :=
  (1+r^2)*ν - 5*r^2

private theorem response_square (r ν x h j : ℝ) (hx : 1-x^2 ≠ 0)
    (hc : (1+r^2)*ν^2=16*r^2) :
    response r x h j =
      squareResponse r ν x h j + angularDeficit r ν * (h^2/2) -
        boundaryIntegrand ν r x h j := by
  unfold response squareResponse angularDeficit boundaryIntegrand
  field_simp [hx]
  linear_combination -x^2 * h^2 * hc

/-- Equation rev:spoke for any regular axial profile, with the singular
weighted integrands integrable and vanishing endpoints. The integrated
cross term is proved by FTC, not assumed. -/
theorem common_spoke_square (r ν : ℝ) (h j : ℝ → ℝ)
    (hc : (1+r^2)*ν^2=16*r^2)
    (hj : ∀ x ∈ uIcc (-1:ℝ) 1, HasDerivAt h (j x) x)
    (hl : h (-1)=0) (hr : h 1=0)
    (hNorm : IntervalIntegrable (fun x => h x ^ 2 / 2) volume (-1) 1)
    (hSq : IntervalIntegrable (fun x => squareResponse r ν x (h x) (j x)) volume (-1) 1)
    (hB : IntervalIntegrable (fun x => boundaryIntegrand ν r x (h x) (j x)) volume (-1) 1) :
    (∫ x in (-1:ℝ)..1, response r x (h x) (j x)) =
      (∫ x in (-1:ℝ)..1, squareResponse r ν x (h x) (j x)) +
      angularDeficit r ν * (∫ x in (-1:ℝ)..1, h x ^ 2 / 2) := by
  have hder : ∀ x ∈ uIcc (-1:ℝ) 1, HasDerivAt
      (fun t => ((1+r^2)*ν)*(t*h t*h t)/2)
      (boundaryIntegrand ν r x (h x) (j x)) x := by
    intro x hx
    have hu := ((((hasDerivAt_id x).mul (hj x hx)).mul (hj x hx)).const_mul
      ((1+r^2)*ν)).div_const 2
    convert hu using 1
    · ext t
      rfl
    · simp [boundaryIntegrand, id]
      ring_nf; simp
  have hb := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hB
  simp [hl, hr] at hb
  calc
    _ = ∫ x in (-1:ℝ)..1, squareResponse r ν x (h x) (j x) +
            angularDeficit r ν * (h x ^ 2 / 2) - boundaryIntegrand ν r x (h x) (j x) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) ?_
      intro x hx
      apply response_square _ _ _ _ _ _ hc
      have hp : 0 < (1-x)*(1+x) := mul_pos (by linarith [hx.2]) (by linarith [hx.1])
      nlinarith
    _ = _ := by
      rw [intervalIntegral.integral_sub (hSq.add (hNorm.const_mul _)) hB,
        intervalIntegral.integral_add hSq (hNorm.const_mul _), intervalIntegral.integral_const_mul, hb, sub_zero]

/-- For the chosen gain ν=4r/√(1+r²), the square coefficient is positive up
to r=4/3, zero at the threshold. This is the necessary angular condition,
not a claim that the equalizing waveform realizes the full dispersion law. -/
theorem deficit_positive_below_threshold (r : ℝ) (hr : 0 < r) (hb : r < 4/3) :
    0 < 4*r*Real.sqrt (1+r^2)-5*r^2 := by
  have hf : (0:ℝ) < 1+r^2 := by positivity
  have hs := Real.sq_sqrt hf.le
  have hsr := Real.sqrt_nonneg (1+r^2)
  have hh : r^2 < (4/3:ℝ)^2 := pow_lt_pow_left₀ hb hr.le (by decide)
  have hsq : (5*r)^2 < (4*Real.sqrt (1+r^2))^2 := by nlinarith
  have hp : 5*r < 4*Real.sqrt (1+r^2) :=
    (sq_lt_sq₀ (by positivity) (by positivity)).1 hsq
  have := mul_pos (sub_pos.mpr hp) hr
  nlinarith

/-- Gain choice in the long manuscript, with the nonzero weight verified. -/
noncomputable def gain (r : ℝ) : ℝ := 4*r/Real.sqrt (1+r^2)

theorem gain_square (r : ℝ) : (1+r^2)*(gain r)^2 = 16*r^2 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1+r^2 by positivity)
  unfold gain
  rw [div_pow, hs, mul_div_left_comm, div_self (show (1+r^2:ℝ) ≠ 0 by positivity), mul_one]
  ring

theorem gain_deficit (r : ℝ) : angularDeficit r (gain r) = 4*r*Real.sqrt (1+r^2)-5*r^2 := by
  have hp : 0 < 1+r^2 := by positivity
  have hs := Real.sq_sqrt hp.le
  have hn := (Real.sqrt_pos.2 hp).ne'
  unfold angularDeficit gain
  field_simp [hn]
  linear_combination (-4*r)*hs

/-- Equal gains and all positive r<4/3 cannot give zero signed moment for a
nonzero axial input, provided the common spoke hypotheses hold. -/
theorem common_spoke_obstructed (r : ℝ) (hr : 0 < r) (hb : r < 4/3)
    (h j : ℝ → ℝ)
    (hj : ∀ x ∈ uIcc (-1:ℝ) 1, HasDerivAt h (j x) x)
    (hl : h (-1)=0) (hR : h 1=0)
    (hNorm : IntervalIntegrable (fun x => h x ^ 2 / 2) volume (-1) 1)
    (hSq : IntervalIntegrable (fun x => squareResponse r (gain r) x (h x) (j x)) volume (-1) 1)
    (hB : IntervalIntegrable (fun x => boundaryIntegrand (gain r) r x (h x) (j x)) volume (-1) 1)
    (occupied : 0 < ∫ x in (-1:ℝ)..1, h x ^ 2 / 2) :
    0 < ∫ x in (-1:ℝ)..1, response r x (h x) (j x) := by
  rw [common_spoke_square r (gain r) h j (gain_square r) hj hl hR hNorm hSq hB]
  apply add_pos_of_nonneg_of_pos
  · refine intervalIntegral.integral_nonneg (by norm_num) ?_
    intro x hx
    have hx' : 0 ≤ 1-x^2 := by
      have hprod : 0 ≤ (1-x)*(1+x) :=
        mul_nonneg (by linarith [hx.2]) (by linarith [hx.1])
      nlinarith
    unfold squareResponse
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hx') (sq_nonneg _)) (by norm_num)
  · rw [gain_deficit]
    exact mul_pos (deficit_positive_below_threshold r hr hb) occupied

#print axioms gain_square
#print axioms gain_deficit
#print axioms common_spoke_obstructed
#print axioms signedAngular_split
#print axioms crossing_even_derivative
#print axioms finite_band_from_signed_integral
#print axioms common_spoke_square
#print axioms deficit_positive_below_threshold
end SAQG.Release.Angular
