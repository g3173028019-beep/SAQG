import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Release.Angular
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Equality and the actual polynomial polarization in rev:spoke.
The abstract angular moment is not treated as a proof of a hard crossing law. -/
namespace SAQG.Release.SpokeExtremizers
open Set Filter MeasureTheory Angular
open scoped Interval Topology
noncomputable section

def w (x : ℝ) : ℝ := 1-x^2

private theorem w_pos (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < w x := by
  have hp : 0 < (1-x)*(1+x) :=
    mul_pos (by linarith [hx.2]) (by linarith [hx.1])
  dsimp [w]
  nlinarith

private theorem w_nonneg (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : 0 ≤ w x := by
  have hp : 0 ≤ (1-x)*(1+x) :=
    mul_nonneg (by linarith [hx.2]) (by linarith [hx.1])
  dsimp [w]
  nlinarith

private theorem w_deriv (x : ℝ) : HasDerivAt w (-2*x) x := by
  convert ((hasDerivAt_id x).pow 2).const_sub 1 using 1
  · rfl
  · simp

abbrev crit : ℝ := 4/3

/-- Critical exponent ν/2 = 8/5 is forced by the manuscript gain relation. -/
theorem critical_gain : gain crit = (16/5:ℝ) ∧ angularDeficit crit (gain crit) = 0 := by
  have h : (1:ℝ)+crit^2 = (5/3)^2 := by norm_num [crit]
  have hs : Real.sqrt ((1:ℝ)+crit^2) = 5/3 := by rw [h, Real.sqrt_sq (by norm_num)]
  have hν : gain crit = (16/5:ℝ) := by rw [gain, hs]; norm_num [crit]
  exact ⟨hν, by rw [hν]; norm_num [angularDeficit, crit]⟩

def criticalProfile (x : ℝ) : ℝ := (w x)^((8:ℝ)/5)

def criticalDerivative (x : ℝ) : ℝ := -(16:ℝ)/5*x*(w x)^((3:ℝ)/5)

/-- The equality waveform is genuinely differentiable through the poles
in the one-dimensional form class, with a continuous first derivative. -/
theorem criticalProfile_hasDerivAt (x : ℝ) :
    HasDerivAt criticalProfile (criticalDerivative x) x := by
  have hd := (Real.hasDerivAt_rpow_const (x := w x) (p := (8:ℝ)/5)
    (Or.inr (by norm_num))).comp x (w_deriv x)
  convert hd using 1
  · rfl
  · unfold criticalDerivative
    rw [show (8:ℝ)/5-1=3/5 by norm_num]
    ring

private theorem critical_cont : Continuous criticalProfile :=
  continuous_iff_continuousAt.mpr fun _ => (criticalProfile_hasDerivAt _).continuousAt

private theorem criticalDerivative_cont : Continuous criticalDerivative := by
  unfold criticalDerivative
  exact ((continuous_const.mul continuous_id).mul
    ((Real.continuous_rpow_const (by norm_num : 0 ≤ (3:ℝ)/5)).comp
      (show Continuous w by unfold w; fun_prop)))

private theorem critical_ode (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    criticalDerivative x + gain crit*x/w x * criticalProfile x = 0 := by
  have h := w_pos x hx
  unfold criticalDerivative criticalProfile
  rw [show (3:ℝ)/5 = 8/5-1 by norm_num, Real.rpow_sub_one h.ne', critical_gain.1]
  ring

private theorem critical_minus : criticalProfile (-1:ℝ) = 0 := by
  unfold criticalProfile w
  norm_num [Real.zero_rpow (by norm_num : (8:ℝ)/5 ≠ 0)]

private theorem critical_plus : criticalProfile 1 = 0 := by
  unfold criticalProfile w
  norm_num [Real.zero_rpow (by norm_num : (8:ℝ)/5 ≠ 0)]

private theorem critical_at_zero : criticalProfile 0 = 1 := by
  simp [criticalProfile,w]

def axialNorm (h : ℝ → ℝ) : ℝ := ∫ x in (-1:ℝ)..1, h x^2/2

def axialMoment (r : ℝ) (h j : ℝ → ℝ) : ℝ :=
  ∫ x in (-1:ℝ)..1, response r x (h x) (j x)

/-- The common-spoke form domain used in the equality test. The one
extra condition over the integrated pairing theorem is continuity of
the derivative in the open interval, to upgrade equality a.e. to an ODE. -/
structure Regular (r : ℝ) (h j : ℝ → ℝ) : Prop where
  derivative : ∀ x ∈ uIcc (-1:ℝ) 1, HasDerivAt h (j x) x
  derivativeCont : ContinuousOn j (Ioo (-1:ℝ) 1)
  minus : h (-1) = 0
  plus : h 1 = 0
  normInt : IntervalIntegrable (fun x => h x^2/2) volume (-1) 1
  squareInt : IntervalIntegrable (fun x => squareResponse r (gain r) x (h x) (j x)) volume (-1) 1
  boundaryInt : IntervalIntegrable (fun x => boundaryIntegrand (gain r) r x (h x) (j x)) volume (-1) 1

private theorem square_cont (r : ℝ) (h j : ℝ → ℝ) (hr : Regular r h j) :
    ContinuousOn (fun x => squareResponse r (gain r) x (h x) (j x)) (Ioo (-1:ℝ) 1) := by
  have hH : ContinuousOn h (Ioo (-1:ℝ) 1) := fun x hx =>
    (hr.derivative x (Ioo_subset_Icc_self hx)).continuousAt.continuousWithinAt
  have hw : Continuous w := by unfold w; fun_prop
  have hd : ContinuousOn (fun x : ℝ => gain r*x/w x) (Ioo (-1:ℝ) 1) :=
    ((continuous_const.mul continuous_id).continuousOn).div hw.continuousOn (fun x hx => (w_pos x hx).ne')
  change ContinuousOn (fun x => (1+r^2)*w x*(j x + (gain r*x/w x)*h x)^2/2) _
  exact ((hw.continuousOn.const_mul _).mul
    ((hr.derivativeCont.add (hd.mul hH)).pow 2)).div_const _

/-- At the exact critical gain the integrated moment is a nonnegative square. -/
theorem critical_moment_eq_square (h j : ℝ → ℝ) (hr : Regular crit h j) :
    axialMoment crit h j = ∫ x in (-1:ℝ)..1, squareResponse crit (gain crit) x (h x) (j x) := by
  unfold axialMoment
  rw [common_spoke_square crit (gain crit) h j (gain_square crit) hr.derivative
    hr.minus hr.plus hr.normInt hr.squareInt hr.boundaryInt, critical_gain.2, zero_mul, add_zero]

theorem critical_moment_nonneg (h j : ℝ → ℝ) (hr : Regular crit h j) :
    0 ≤ axialMoment crit h j := by
  rw [critical_moment_eq_square h j hr]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (w_nonneg x hx)) (sq_nonneg _)) (by norm_num)

private theorem square_zero_pointwise (h j : ℝ → ℝ) (hr : Regular crit h j)
    (hz : axialMoment crit h j = 0) :
    ∀ x ∈ Ioo (-1:ℝ) 1, j x + gain crit*x/w x*h x = 0 := by
  let f : ℝ → ℝ := fun x => squareResponse crit (gain crit) x (h x) (j x)
  let S := Ioo (-1:ℝ) 1
  have hF : IntegrableOn f S := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp hr.squareInt
  have h₀ : ∫ x in S, f x = 0 := by
    simpa only [critical_moment_eq_square h j hr, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, S, f] using hz
  have hn : 0 ≤ᵐ[volume.restrict S] f := by
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet S from measurableSet_Ioo)] with x hx
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (w_pos x hx).le) (sq_nonneg _)) (by norm_num)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hn hF).mp h₀
  have he : EqOn f (fun _ => (0:ℝ)) S :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (square_cont crit h j hr) continuousOn_const
  intro x hx
  have hsq0 := he hx
  change (1+crit^2)*w x*(j x+gain crit*x/w x*h x)^2/2 = 0 at hsq0
  have hw := w_pos x hx
  rcases (div_eq_zero_iff.mp hsq0) with h' | h'
  · rcases mul_eq_zero.mp h' with h'' | h''
    · exact ((mul_pos (by positivity : 0 < (1+crit^2:ℝ)) hw).ne' h'').elim
    · exact sq_eq_zero_iff.mp h''
  · norm_num at h'

private theorem critical_quotient_constant (h j : ℝ → ℝ) (hr : Regular crit h j)
    (hODE : ∀ x ∈ Ioo (-1:ℝ) 1, j x + gain crit*x/w x*h x = 0) :
    ∀ x ∈ Ioo (-1:ℝ) 1, h x = h 0 * criticalProfile x := by
  let S := Ioo (-1:ℝ) 1
  let f (x : ℝ) := h x/criticalProfile x
  have hp (x : ℝ) (hx : x ∈ S) : 0 < criticalProfile x := Real.rpow_pos_of_pos (w_pos x hx) _
  have hD (x : ℝ) (hx : x ∈ S) : HasDerivAt f 0 x := by
    have hd := (hr.derivative x (Ioo_subset_Icc_self hx)).div
      (criticalProfile_hasDerivAt x) (hp x hx).ne'
    have hj := hODE x hx
    have hq := critical_ode x hx
    have ht : j x = -(gain crit*x/w x*h x) := by linarith
    have ht' : criticalDerivative x = -(gain crit*x/w x*criticalProfile x) := by linarith
    rw [ht, ht'] at hd
    convert hd using 1
    ring
  intro x hx
  have h0 : (0:ℝ) ∈ S := by norm_num [S]
  have he : f x = f 0 := isOpen_Ioo.is_const_of_deriv_eq_zero
    (convex_Ioo _ _).isPreconnected (fun y hy => (hD y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hD y hy).deriv) hx h0
  change h x/criticalProfile x = h 0/criticalProfile 0 at he
  rw [critical_at_zero, div_one] at he
  exact (div_eq_iff (hp x hx).ne').mp he

/-- A regular waveform at the borderline can have zero moment only if it
has the exact rpow shape, with its endpoints included. -/
theorem critical_equality_unique (h j : ℝ → ℝ) (hr : Regular crit h j)
    (hz : axialMoment crit h j = 0) :
    EqOn h (fun x => h 0*criticalProfile x) (Icc (-1:ℝ) 1) := by
  intro x hx
  by_cases hi : x ∈ Ioo (-1:ℝ) 1
  · exact critical_quotient_constant h j hr (square_zero_pointwise h j hr hz) x hi
  · have he : x = -1 ∨ x = 1 := by
      by_contra hn
      push Not at hn
      exact hi ⟨lt_of_le_of_ne hx.1 (Ne.symm hn.1), lt_of_le_of_ne hx.2 hn.2⟩
    rcases he with rfl | rfl
    · simp [hr.minus, critical_minus]
    · simp [hr.plus, critical_plus]

/-- Nonzero equality profiles are genuine members of the manuscript's weighted
domain. No implicit singular endpoint contribution is left to be discarded. -/
theorem critical_candidate_regular (c : ℝ) :
    Regular crit (fun x => c*criticalProfile x) (fun x => c*criticalDerivative x) := by
  have hH := critical_cont.const_mul c
  have hJ := criticalDerivative_cont.const_mul c
  refine ⟨fun x _ => (criticalProfile_hasDerivAt x).const_mul c, hJ.continuousOn, ?_, ?_, ?_, ?_, ?_⟩
  · simp [critical_minus]
  · simp [critical_plus]
  · exact ((hH.pow 2).div_const 2).intervalIntegrable _ _
  · refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ) ≤ 1)).mpr ?_
    refine (integrable_zero _ _ _).congr (Filter.EventuallyEq.symm ?_)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(-1:ℝ)) (b:=1))] with x hx
    have he : c*criticalDerivative x + gain crit*x/w x*(c*criticalProfile x) = 0 := by
      linear_combination c * critical_ode x hx
    change (1+crit^2)*w x*(c*criticalDerivative x + gain crit*x/w x*(c*criticalProfile x))^2/2 = 0
    rw [he]
    simp
  · have hc : Continuous (fun x => boundaryIntegrand (gain crit) crit x
        (c*criticalProfile x) (c*criticalDerivative x)) := by
      unfold boundaryIntegrand
      fun_prop
    exact hc.intervalIntegrable _ _

/-- Actual minimum attainment, not merely a formal zero of the squared
first-order expression. The attained profile is nonzero whenever c ≠ 0. -/
theorem critical_candidate_attains (c : ℝ) :
    axialMoment crit (fun x => c*criticalProfile x) (fun x => c*criticalDerivative x) = 0 := by
  rw [critical_moment_eq_square _ _ (critical_candidate_regular c)]
  calc
    _ = ∫ _ in (-1:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro x hx
      have he : c*criticalDerivative x + gain crit*x/w x*(c*criticalProfile x) = 0 := by
        linear_combination c * critical_ode x hx
      change (1+crit^2)*w x*(c*criticalDerivative x + gain crit*x/w x*(c*criticalProfile x))^2/2 = 0
      rw [he]
      simp
    _ = 0 := intervalIntegral.integral_zero

/-- Uniqueness and attainment together at fixed nonzero occupation. -/
theorem critical_candidate_occupied (c : ℝ) (hc : c ≠ 0) :
    0 < axialNorm (fun x => c*criticalProfile x) := by
  unfold axialNorm
  refine intervalIntegral.integral_pos (by norm_num) (((critical_cont.const_mul c).pow 2).div_const 2).continuousOn
    (fun x _ => by positivity) ⟨0, by norm_num, ?_⟩
  simp only [critical_at_zero, mul_one]
  exact div_pos (sq_pos_of_ne_zero hc) (by norm_num)

#print axioms critical_gain
#print axioms criticalProfile_hasDerivAt
#print axioms critical_moment_eq_square
#print axioms critical_moment_nonneg
#print axioms critical_equality_unique
#print axioms critical_candidate_regular
#print axioms critical_candidate_attains
#print axioms critical_candidate_occupied

/-- Elementary polynomial projected tidal polarization of the manuscript. -/
def spokePoly (x : ℝ) : ℝ := (w x)^2

def spokePolyD (x : ℝ) : ℝ := -4*x*w x

def spokePolyDD (x : ℝ) : ℝ := 12*x^2-4

private theorem spokePoly_deriv (x : ℝ) : HasDerivAt spokePoly (spokePolyD x) x := by
  convert (w_deriv x).pow 2 using 1
  · rfl
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, spokePolyD]
    ring

private theorem spokePolyD_deriv (x : ℝ) : HasDerivAt spokePolyD (spokePolyDD x) x := by
  have h := (((hasDerivAt_id x).const_mul (-4)).mul (w_deriv x))
  convert h using 1
  · rfl
  · simp only [w, spokePolyDD, id_eq]
    ring

/-- The associated Legendre operator with azimuthal number m=4 has
eigenvalue -4(4+1) on the actual polynomial. -/
theorem spokePoly_spin_four_eigen (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    w x*spokePolyDD x - 2*x*spokePolyD x - 16/w x*spokePoly x = -20*spokePoly x := by
  have hn := (w_pos x hx).ne'
  unfold spokePolyDD spokePolyD spokePoly
  field_simp [hn]
  unfold w
  ring

def polyNormPrimitive (x : ℝ) : ℝ :=
  x/2 - 2*x^3/3 + 3*x^5/5 - 2*x^7/7 + x^9/18

def polyGradientPrimitive (x : ℝ) : ℝ :=
  8*x^3/3 - 24*x^5/5 + 24*x^7/7 - 8*x^9/9

def polyAzimuthPrimitive (x : ℝ) : ℝ :=
  8*x - 8*x^3 + 24*x^5/5 - 8*x^7/7

private theorem polyNorm_primitive (x : ℝ) :
    HasDerivAt polyNormPrimitive (spokePoly x^2/2) x := by
  have h1 := (hasDerivAt_id x).div_const 2
  have h2 := (((hasDerivAt_id x).pow 3).const_mul 2).div_const 3
  have h3 := (((hasDerivAt_id x).pow 5).const_mul 3).div_const 5
  have h4 := (((hasDerivAt_id x).pow 7).const_mul 2).div_const 7
  have h5 := ((hasDerivAt_id x).pow 9).div_const 18
  have h := ((((h1.sub h2).add h3).sub h4).add h5)
  convert h using 1
  · rfl
  · simp [spokePoly,w]
    ring

private theorem polyGradient_primitive (x : ℝ) :
    HasDerivAt polyGradientPrimitive (w x*spokePolyD x^2/2) x := by
  have h1 := (((hasDerivAt_id x).pow 3).const_mul 8).div_const 3
  have h2 := (((hasDerivAt_id x).pow 5).const_mul 24).div_const 5
  have h3 := (((hasDerivAt_id x).pow 7).const_mul 24).div_const 7
  have h4 := (((hasDerivAt_id x).pow 9).const_mul 8).div_const 9
  have h := (((h1.sub h2).add h3).sub h4)
  convert h using 1
  · rfl
  · simp [spokePolyD,w]
    ring

private theorem polyAzimuth_primitive (x : ℝ) :
    HasDerivAt polyAzimuthPrimitive (8*(w x)^3) x := by
  have h := (((((hasDerivAt_id x).const_mul 8).sub
        (((hasDerivAt_id x).pow 3).const_mul 8)).add
        (((hasDerivAt_id x).pow 5).const_mul 24 |>.div_const 5)).sub
        (((hasDerivAt_id x).pow 7).const_mul 8 |>.div_const 7))
  convert h using 1
  · rfl
  · simp [w]
    ring

private theorem polyNormInt : IntervalIntegrable (fun x => spokePoly x^2/2) volume (-1) 1 := by
  apply Continuous.intervalIntegrable
  unfold spokePoly w
  fun_prop

private theorem polyGradientInt : IntervalIntegrable (fun x => w x*spokePolyD x^2/2) volume (-1) 1 := by
  apply Continuous.intervalIntegrable
  unfold spokePolyD w
  fun_prop

private theorem polyAzimuthInt : IntervalIntegrable (fun x => 8*(w x)^3) volume (-1) 1 := by
  apply Continuous.intervalIntegrable
  unfold w
  fun_prop

theorem spokePoly_norm_exact : axialNorm spokePoly = 128/315 := by
  unfold axialNorm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => polyNorm_primitive x) polyNormInt]
  norm_num [polyNormPrimitive]

theorem spokePoly_gradient_exact : (∫ x in (-1:ℝ)..1, w x*spokePolyD x^2/2) = 256/315 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => polyGradient_primitive x) polyGradientInt]
  norm_num [polyGradientPrimitive]

theorem spokePoly_azimuth_exact : (∫ x in (-1:ℝ)..1, 8*(w x)^3) = 256/35 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => polyAzimuth_primitive x) polyAzimuthInt]
  norm_num [polyAzimuthPrimitive]

/-- The original polynomial has the actual normalized two- and twenty-unit
Laplace moments in the m=0 and m=4 sectors respectively. -/
theorem spokePoly_normalized_moments :
    (∫ x in (-1:ℝ)..1, w x*spokePolyD x^2/2) / axialNorm spokePoly = 2 ∧
    (∫ x in (-1:ℝ)..1, (w x*spokePolyD x^2+16/w x*spokePoly x^2)/2) / axialNorm spokePoly = 20 := by
  rw [spokePoly_norm_exact, spokePoly_gradient_exact]
  have he : (∫ x in (-1:ℝ)..1, (w x*spokePolyD x^2+16/w x*spokePoly x^2)/2) =
      ∫ x in (-1:ℝ)..1, w x*spokePolyD x^2/2+8*(w x)^3 := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    dsimp only [spokePoly]
    field_simp [(w_pos x hx).ne']
    ring
  rw [he, intervalIntegral.integral_add polyGradientInt polyAzimuthInt, spokePoly_gradient_exact, spokePoly_azimuth_exact]
  norm_num

/-- The polynomial saturates the signed cancellation only at gain √2
for nonnegative gains, strictly larger than the variational bound 4/3. -/
theorem spokePoly_signed_moment (r : ℝ) :
    axialMoment r spokePoly spokePolyD = (128/315)*(2-r^2) := by
  unfold axialMoment
  have he : (∫ x in (-1:ℝ)..1, response r x (spokePoly x) (spokePolyD x)) =
      ∫ x in (-1:ℝ)..1, (1+r^2)*(w x*spokePolyD x^2/2) +
        r^2*(8*(w x)^3-21*(spokePoly x^2/2)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    unfold response
    change ((1+r^2)*w x*(spokePolyD x)^2+(16*r^2/w x-21*r^2)*(spokePoly x)^2)/2 = _
    unfold spokePoly
    field_simp [(w_pos x hx).ne']
    ring
  have hc := polyNormInt.const_mul 21
  have hw := polyAzimuthInt.sub hc
  rw [he, intervalIntegral.integral_add (polyGradientInt.const_mul _) (hw.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub polyAzimuthInt hc, spokePoly_gradient_exact, spokePoly_azimuth_exact,
    intervalIntegral.integral_const_mul]
  change (1+r^2)*(256/315)+r^2*(256/35-21*axialNorm spokePoly) = _
  rw [spokePoly_norm_exact]
  ring

theorem spokePoly_cancel_iff (r : ℝ) (hr : 0 ≤ r) :
    axialMoment r spokePoly spokePolyD = 0 ↔ r = Real.sqrt 2 := by
  rw [spokePoly_signed_moment]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · intro h
    have h' : r^2 = 2 := by nlinarith
    exact (sq_eq_sq₀ hr (Real.sqrt_nonneg 2)).mp (h'.trans hs.symm)
  · rintro rfl
    rw [hs, sub_self, mul_zero]

def spinFourCartesian (x y : ℝ) : ℂ := ((x:ℂ)+(y:ℂ)*Complex.I)^4

/-- Actual homogeneous degree-four polynomial, independent of the third
coordinate of the ambient sphere. -/
theorem spinFour_homogeneous (x y t : ℝ) :
    spinFourCartesian (t*x) (t*y) = (t:ℂ)^4*spinFourCartesian x y := by
  unfold spinFourCartesian
  push_cast
  ring

private theorem spinFour_dx (x y : ℝ) :
    HasDerivAt (fun u => spinFourCartesian u y) (4*((x:ℂ)+(y:ℂ)*Complex.I)^3) x := by
  have h : HasDerivAt (fun u : ℝ => (u:ℂ)+(y:ℂ)*Complex.I) 1 x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x:=x)).add_const ((y:ℂ)*Complex.I)
  convert h.pow 4 using 1
  · rfl
  · simp

private theorem spinFour_dy (x y : ℝ) :
    HasDerivAt (fun u => spinFourCartesian x u)
      (4*((x:ℂ)+(y:ℂ)*Complex.I)^3*Complex.I) y := by
  have h : HasDerivAt (fun u : ℝ => (x:ℂ)+(u:ℂ)*Complex.I) Complex.I y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x:=y)).mul_const Complex.I).const_add (x:ℂ)
  exact h.pow 4

/-- The actual Cartesian harmonic identity. Since the polynomial has no
third-coordinate dependence this is also its full Laplacian in ℝ³. -/
theorem spinFour_cartesian_harmonic (x y : ℝ) :
    deriv (fun u => deriv (fun v => spinFourCartesian v y) u) x +
      deriv (fun u => deriv (fun v => spinFourCartesian x v) u) y = 0 := by
  have hx : HasDerivAt (fun u : ℝ => (u:ℂ)+(y:ℂ)*Complex.I) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x:=x)).add_const ((y:ℂ)*Complex.I)
  have hy : HasDerivAt (fun u : ℝ => (x:ℂ)+(u:ℂ)*Complex.I) Complex.I y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x:=y)).mul_const Complex.I).const_add (x:ℂ)
  have hxx : HasDerivAt (fun u : ℝ => 4*((u:ℂ)+(y:ℂ)*Complex.I)^3)
      (12*((x:ℂ)+(y:ℂ)*Complex.I)^2) x := by
    convert (hx.pow 3).const_mul 4 using 1
    norm_num [← mul_assoc]
  have hyy : HasDerivAt (fun u : ℝ => 4*((x:ℂ)+(u:ℂ)*Complex.I)^3*Complex.I)
      (-12*((x:ℂ)+(y:ℂ)*Complex.I)^2) y := by
    convert ((hy.pow 3).const_mul 4).mul_const Complex.I using 1
    norm_num only [Nat.cast_ofNat, Nat.reduceSub]
    linear_combination (-12*((x:ℂ)+(y:ℂ)*Complex.I)^2)*Complex.I_sq
  rw [funext (fun u => (spinFour_dx u y).deriv), funext (fun u => (spinFour_dy x u).deriv),
    hxx.deriv, hyy.deriv]
  ring

/-- Identification of the actual spherical azimuthal factors with the
homogeneous harmonic polynomial, not just a matching scalar moment. -/
theorem spinFour_on_unit_sphere (μ φ : ℝ) (hμ : μ ∈ Icc (-1:ℝ) 1) :
    spinFourCartesian (Real.sqrt (w μ)*Real.cos φ) (Real.sqrt (w μ)*Real.sin φ) =
      (spokePoly μ:ℂ)*Complex.exp ((4:ℂ)*(φ:ℂ)*Complex.I) := by
  unfold spinFourCartesian spokePoly
  push_cast
  let A : ℂ := (Real.sqrt (w μ):ℂ)
  change (A*Complex.cos (φ:ℂ)+A*Complex.sin (φ:ℂ)*Complex.I)^4 =
    (w μ:ℂ)^2 * Complex.exp (4*(φ:ℂ)*Complex.I)
  have hfactor : A*Complex.cos (φ:ℂ)+A*Complex.sin (φ:ℂ)*Complex.I =
      A*(Complex.cos (φ:ℂ)+Complex.sin (φ:ℂ)*Complex.I) := by ring
  rw [hfactor, mul_pow, ← Complex.exp_mul_I, ← Complex.exp_natCast_mul]
  have hsq : A^2 = (w μ:ℂ) := by
    dsimp [A]
    exact_mod_cast Real.sq_sqrt (w_nonneg μ hμ)
  have hfour : A^4 = (w μ:ℂ)^2 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, hsq]
  rw [hfour]
  congr 2
  push_cast
  ring

#print axioms spokePoly_spin_four_eigen
#print axioms spokePoly_norm_exact
#print axioms spokePoly_gradient_exact
#print axioms spokePoly_azimuth_exact
#print axioms spokePoly_normalized_moments
#print axioms spokePoly_signed_moment
#print axioms spokePoly_cancel_iff
#print axioms spinFour_homogeneous
#print axioms spinFour_cartesian_harmonic
#print axioms spinFour_on_unit_sphere

/-- The formal critical waveform belongs to the C¹ angular-form class,
but its pole quotient cannot have the stronger fourth-order transverse
vanishing required of profiles with bounded h/(1-x²)². -/
theorem critical_pole_quotient (c : ℝ) (hc : c ≠ 0) :
    Tendsto (fun x : ℝ => |c*criticalProfile x|/(w x)^2) (𝓝[<] (1:ℝ)) atTop := by
  have hLo : ∀ᶠ x : ℝ in 𝓝[<] (1:ℝ), x ∈ Ioi (-1:ℝ) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1:ℝ) < 1))
  have hHi : ∀ᶠ x : ℝ in 𝓝[<] (1:ℝ), x ∈ Iio (1:ℝ) :=
    self_mem_nhdsWithin
  have hI : ∀ᶠ x : ℝ in 𝓝[<] (1:ℝ), x ∈ Ioo (-1:ℝ) 1 := hLo.and hHi
  have hW : Tendsto w (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
    have hC : Continuous w := by unfold w; fun_prop
    have h₀ : w 1 = 0 := by norm_num [w]
    change Tendsto w (𝓝[<] (1:ℝ)) (𝓝 (0:ℝ) ⊓ 𝓟 (Ioi 0))
    have hc' : Tendsto w (𝓝[<] (1:ℝ)) (𝓝 (w 1)) :=
      hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [h₀] at hc'
    exact tendsto_inf.mpr ⟨hc', tendsto_principal.mpr (hI.mono fun x hx => w_pos x hx)⟩
  have hR := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(2:ℝ)/5 < 0)).comp hW
  have ht := hR.const_mul_atTop (abs_pos.mpr hc)
  apply ht.congr'
  filter_upwards [hI] with x hx
  change |c| * (w x)^(-(2:ℝ)/5) = |c*criticalProfile x|/(w x)^2
  rw [abs_mul, abs_of_pos (show 0 < criticalProfile x from Real.rpow_pos_of_pos (w_pos x hx) _)]
  unfold criticalProfile
  rw [show -(2:ℝ)/5 = 8/5-2 by norm_num, Real.rpow_sub (w_pos x hx)]
  norm_num [Real.rpow_natCast]
  ring

/-- If the stronger bounded pole quotient is imposed, an occupied regular
profile cannot attain zero at the borderline. The weaker C¹/integrable
class above really does attain it. -/
theorem stricter_pole_condition_excludes_critical_equality (h j : ℝ → ℝ)
    (hr : Regular crit h j) (hOcc : 0 < axialNorm h)
    (hPole : ∃ M : ℝ, ∀ᶠ x in 𝓝[<] (1:ℝ), |h x|/(w x)^2 ≤ M) :
    0 < axialMoment crit h j := by
  have hn := critical_moment_nonneg h j hr
  by_contra! hNot
  have he := critical_equality_unique h j hr (le_antisymm hNot hn)
  have hc : h 0 ≠ 0 := by
    intro h0
    have hz : axialNorm h = 0 := by
      unfold axialNorm
      calc
        _ = ∫ _ in (-1:ℝ)..1, (0:ℝ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
          intro x hx
          change h x^2/2 = 0
          rw [he (Ioo_subset_Icc_self hx), h0]
          simp
        _ = 0 := intervalIntegral.integral_zero
    exact hOcc.ne' hz
  obtain ⟨M, hM⟩ := hPole
  have ht := critical_pole_quotient (h 0) hc
  have hLo : ∀ᶠ x : ℝ in 𝓝[<] (1:ℝ), x ∈ Ioi (-1:ℝ) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1:ℝ) < 1))
  have hHi : ∀ᶠ x : ℝ in 𝓝[<] (1:ℝ), x ∈ Iio (1:ℝ) :=
    self_mem_nhdsWithin
  have hEv : ∀ᶠ x : ℝ in 𝓝[<] (1:ℝ),
      M+1 ≤ |h 0*criticalProfile x|/(w x)^2 := ht.eventually_ge_atTop (M+1)
  obtain ⟨x,⟨hx,hx'⟩,hbig,hsmall⟩ := ((hLo.and hHi).and (hEv.and hM)).exists
  have hEq := he (Ioo_subset_Icc_self (show x ∈ Ioo (-1:ℝ) 1 from ⟨hx,hx'⟩))
  change h x = h 0*criticalProfile x at hEq
  rw [← hEq] at hbig
  linarith

theorem spokePoly_pole_quotient (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    |spokePoly x|/(w x)^2 = 1 := by
  have hw := w_pos x hx
  rw [spokePoly, abs_of_nonneg (sq_nonneg _), div_self (pow_ne_zero _ hw.ne')]

#print axioms critical_pole_quotient
#print axioms stricter_pole_condition_excludes_critical_equality
#print axioms spokePoly_pole_quotient

/-- With the extra bounded pole quotient, any occupied regular
cancelling spoke must exceed the critical gain strictly. The manuscript's
weaker weighted form only requires the non-strict bound. -/
theorem stronger_pole_requires_strict_gain (r : ℝ) (hr₀ : 0 < r) (h j : ℝ → ℝ)
    (hr : Regular r h j) (hOcc : 0 < axialNorm h)
    (hPole : ∃ M : ℝ, ∀ᶠ x in 𝓝[<] (1:ℝ), |h x|/(w x)^2 ≤ M)
    (hz : axialMoment r h j = 0) : crit < r := by
  by_contra! hnGain
  rcases lt_or_eq_of_le hnGain with hlt | he
  · exact (common_spoke_obstructed r hr₀ hlt h j hr.derivative
      hr.minus hr.plus hr.normInt hr.squareInt hr.boundaryInt hOcc).ne' hz
  · subst r
    exact (stricter_pole_condition_excludes_critical_equality h j hr hOcc hPole).ne' hz

#print axioms stronger_pole_requires_strict_gain


/-- Real and imaginary quadratures of the actual complex axial norm form.
The normalized spin sum is additive in these components. -/
def complexMoment (r : ℝ) (h j : ℝ → ℂ) : ℝ :=
  axialMoment r (fun x => (h x).re) (fun x => (j x).re) +
  axialMoment r (fun x => (h x).im) (fun x => (j x).im)

theorem complex_density_split (r x : ℝ) (h j : ℂ) :
    ((1+r^2)*w x*‖j‖^2 + (16*r^2/w x-21*r^2)*‖h‖^2)/2 =
      response r x h.re j.re + response r x h.im j.im := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, response, w]
  ring

/-- A full complex waveform has the same unique shape with a common
complex multiplier; its two quadratures may not choose unrelated profiles. -/
theorem critical_complex_equality_unique (h j : ℝ → ℂ)
    (hr : Regular crit (fun x => (h x).re) (fun x => (j x).re))
    (hi : Regular crit (fun x => (h x).im) (fun x => (j x).im))
    (hz : complexMoment crit h j = 0) :
    EqOn h (fun x => h 0*(criticalProfile x:ℂ)) (Icc (-1:ℝ) 1) := by
  have hR := critical_moment_nonneg _ _ hr
  have hI := critical_moment_nonneg _ _ hi
  have heR := critical_equality_unique _ _ hr (by unfold complexMoment at hz; linarith)
  have heI := critical_equality_unique _ _ hi (by unfold complexMoment at hz; linarith)
  intro x hx
  apply Complex.ext
  · simpa [Complex.mul_re] using heR hx
  · simpa [Complex.mul_im] using heI hx

theorem critical_complex_candidate_attains (c : ℂ) :
    complexMoment crit (fun x => c*(criticalProfile x:ℂ))
      (fun x => c*(criticalDerivative x:ℂ)) = 0 := by
  simpa [complexMoment, Complex.mul_re, Complex.mul_im] using
    (congrArg₂ (·+·) (critical_candidate_attains c.re) (critical_candidate_attains c.im))

#print axioms complex_density_split
#print axioms critical_complex_equality_unique
#print axioms critical_complex_candidate_attains

end
end SAQG.Release.SpokeExtremizers
