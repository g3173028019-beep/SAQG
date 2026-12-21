import Causal.Unitary
import Foundation.Microgeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Consequences and bounds for the finite-support and retarded pair response,
sixth-edition long manuscript, exact references in Coverage.md. -/
namespace SAQG.Causal
open MeasureTheory Set
noncomputable section

/-- §12.7: c=2F from the same measured guide preparation, not a new
oscillator mass. Uses the measured normalization of the guide. -/
theorem charge_from_preparation (g : SAQG.Foundation.GuideCalibration ℝ)
    (gOk : g.Normalized) (hπ : g.pi ≠ 0) :
    2*g.coupling = SAQG.Foundation.natScalar g.copies*g.workPerLength/(2*g.pi) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hπ), ← gOk]
  ring

def resolvedAffineReturn (C a E Z x y I : ℝ) : ℝ := I*refinedInterval C a E Z x y

/-- §12.7, exact operational prediction for a balanced classical source
using the actual constructed refined interval (not a symbolic order parameter). -/
theorem balanced_experiment_return (C a E Z x y I q p : ℝ) :
    (q+refinedInterval C a E Z x y*(p+I))-
    (q+refinedInterval C a E Z x y*p) = resolvedAffineReturn C a E Z x y I := by
  unfold resolvedAffineReturn
  ring

/-- Eq. len:kernel. The Dirac trace plus the scalar partner collapses to the
shared external z numerator and exactly two inverse-line terms. -/
theorem pair_numerator (k2 kp2 kkp p2 μ ν : ℝ) (geom : p2=k2+kp2-2*kkp) :
    -2*(kkp+μ*ν) - (μ-ν)^2 = p2-(k2+μ^2)-(kp2+ν^2) := by
  rw [geom]
  ring

def ringMomentum (θ ell : ℝ) (n : ℤ) : ℝ := (2*Real.pi*n+θ)/ell
def probeMomentum (ell : ℝ) (h : ℤ) : ℝ := 2*Real.pi*h/ell

/-- Eq. len:kernel. Preserved spin-structure momentum reindexing at finite
circumference, valid for arbitrary boundary angle θ. No shift of a divergent
sum or regulator is assumed by this identity. -/
theorem ring_momentum_shift (θ ell : ℝ) (n h : ℤ) :
    ringMomentum θ ell n + probeMomentum ell h = ringMomentum θ ell (n+h) := by
  unfold ringMomentum probeMomentum
  push_cast
  rw [← add_div]
  congr 1
  ring

def ringSumShift (h : ℤ) : ℤ ≃ ℤ where
  toFun x := x+h
  invFun x := x-h
  left_inv := by intro i; change (i+h)-h=i; omega
  right_inv := by intro i; change (i-h)+h=i; omega

/-- With a convergent integer-indexed prescription, the shift of the whole
series is legitimate; no rearrangement of a divergent bare integral. -/
theorem ring_sum_invariant (f : ℤ → ℝ) (h : ℤ) :
    ∑' n : ℤ, f (n+h) = ∑' n : ℤ, f n :=
  (ringSumShift h).tsum_eq f

def threshold (m n : ℝ) : ℝ := (m+n)^2
def pseudoThreshold (m n : ℝ) : ℝ := (m-n)^2
def pairCut (m n s : ℝ) : ℝ :=
  if threshold m n < s then s / Real.sqrt ((s-threshold m n)*(s-pseudoThreshold m n))
  else 0

theorem phase_space_factors (m n s : ℝ) :
    (s-(m^2+n^2))^2-(2*m*n)^2 =
       (s-threshold m n)*(s-pseudoThreshold m n) := by
  simp only [threshold,pseudoThreshold]
  ring

/-- Eq. pw:cut. The mass difference produces no open band. The strict
cut support begins exactly above the sum-mass threshold. -/
theorem pair_cut_positive_iff (m n s : ℝ) (hm : 0<m) (hn : 0<n) :
    0<pairCut m n s ↔ threshold m n < s := by
  have hsep : pseudoThreshold m n < threshold m n := by
    unfold threshold pseudoThreshold
    nlinarith [mul_pos hm hn]
  unfold pairCut
  split <;> rename_i h
  · refine ⟨fun _ => h, fun _ => ?_⟩
    apply div_pos
    · exact lt_of_le_of_lt (sq_nonneg _) h
    · exact Real.sqrt_pos.2 (mul_pos (sub_pos.2 h) (sub_pos.2 (hsep.trans h)))
  · simp [h]

/-- In the strict window below A₁₂ and for a nondecreasing mass spectrum,
only the (1,1) ordered pair can contribute; exchanging the legs does nothing.
Requires actual lower gap measurements and ordering, not merely positivity. -/
theorem only_light_pair {N : ℕ} (m : Fin (N+2) → ℝ) (hm : ∀ i, 0<m i)
    (mono : Monotone m) (s : ℝ) (small : s≤threshold (m 0) (m 1))
    (i j : Fin (N+2)) (heavy : i ≠ 0 ∨ j ≠ 0) :
    pairCut (m i) (m j) s=0 := by
  have hi : m 0 ≤ m i := mono (by exact Fin.zero_le i)
  have hj : m 0 ≤ m j := mono (by exact Fin.zero_le j)
  have f (k : Fin (N+2)) (hk : k≠0) : m 1≤m k := mono (by
    have h : (k:ℕ) ≠ 0 := fun e => hk (Fin.ext e)
    change (1:ℕ)≤(k:ℕ)
    omega)
  have hsum : m 0 + m 1 ≤ m i+m j := by
    rcases heavy with h | h
    · linarith [f i h]
    · linarith [f j h]
  have hA : threshold (m 0) (m 1) ≤ threshold (m i) (m j) := by
    unfold threshold
    exact pow_le_pow_left₀ (by positivity [hm 0,hm 1]) hsum 2
  unfold pairCut
  exact ite_eq_right (not_lt.mpr (small.trans hA))

/-- §30.3 concrete two-active-mass response in the normalized variable u. -/
def edgeDeficit (t : ℝ) : ℝ := 2*t*(1-t)/(1-2*t+2*t^2)

theorem edgeDenominator_pos (t : ℝ) : 0 < 1-2*t+2*t^2 := by nlinarith [sq_nonneg (2*t-1)]

theorem pulse_point_bounds (t : ℝ) (h₁ : 0≤t) (h₂ : t≤1/4) :
    2*t ≤ edgeDeficit t ∧ edgeDeficit t ≤ 12*t/5 := by
  have d := edgeDenominator_pos t
  unfold edgeDeficit
  constructor
  · apply (le_div_iff₀ d).2
    nlinarith [mul_nonneg (sq_nonneg t) (show 0≤1-2*t by linarith)]
  · apply (div_le_iff₀ d).2
    have hp := mul_nonneg h₁ (mul_nonneg (show 0≤1-3*t by linarith) (show 0≤1-4*t by linarith))
    nlinarith

theorem pulse_mid_strict :
    2*(1/8:ℝ)<edgeDeficit (1/8) ∧ edgeDeficit (1/8)<12*(1/8:ℝ)/5 := by
  norm_num [edgeDeficit]

/-- Write u=1-v² for the probability law du/(2√(1−u)),
so v is uniform on [0,1] and t=u/4. This removes the integrable endpoint
singularity from the concrete response. -/
def exposureCoord (v : ℝ) : ℝ := (1-v^2)/4
def concretePulse : ℝ := ∫ v in (0:ℝ)..1, (1-edgeDeficit (exposureCoord v))

theorem exposure_mean : (∫ v in (0:ℝ)..1, exposureCoord v) = 1/6 := by
  unfold exposureCoord
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub intervalIntegrable_const (by
    exact (by fun_prop : Continuous (fun v : ℝ => v^2)).intervalIntegrable _ _)]
  rw [integral_pow]
  norm_num [intervalIntegral.integral_const]

theorem exposure_range (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    0≤exposureCoord v ∧ exposureCoord v≤1/4 := by
  unfold exposureCoord
  constructor
  · nlinarith [mul_nonneg hv.1 (show 0≤1-v by linarith [hv.2]), hv.2]
  · nlinarith [sq_nonneg v]

theorem pulse_bounds_integrated : (3/5:ℝ) < concretePulse ∧ concretePulse < 2/3 := by
  let f := exposureCoord
  let g := fun x => edgeDeficit (f x)
  have fc : Continuous f := by unfold f exposureCoord; fun_prop
  have econt : Continuous edgeDeficit := by
    unfold edgeDeficit
    have c1 : Continuous (fun t : ℝ => 2*t*(1-t)) := by fun_prop
    have c2 : Continuous (fun t : ℝ => 1-2*t+2*t^2) := by fun_prop
    exact c1.div c2 (fun t => (edgeDenominator_pos t).ne')
  have gc : Continuous g := econt.comp fc
  have hL : (∫ x in (0:ℝ)..1, 2*f x) < ∫ x in (0:ℝ)..1, g x := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one (by fun_prop) gc.continuousOn
    · intro x hx
      exact (pulse_point_bounds (exposureCoord x) (exposure_range x ⟨hx.1.le,hx.2⟩).1
        (exposure_range x ⟨hx.1.le,hx.2⟩).2).1
    · refine ⟨Real.sqrt (1/2), ⟨Real.sqrt_nonneg _, (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩⟩,?_⟩
      have e : f (Real.sqrt (1/2)) = 1/8 := by norm_num [f,exposureCoord,Real.sq_sqrt]
      change 2*f _ < edgeDeficit (f _)
      rw [e]
      exact pulse_mid_strict.1
  have hU : (∫ x in (0:ℝ)..1, g x) < ∫ x in (0:ℝ)..1, (12/5)*f x := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one gc.continuousOn (by fun_prop)
    · intro x hx
      have r := exposure_range x ⟨hx.1.le,hx.2⟩
      have h := (pulse_point_bounds (exposureCoord x) r.1 r.2).2
      dsimp [f,g] at h ⊢
      linarith
    · refine ⟨Real.sqrt (1/2), ⟨Real.sqrt_nonneg _,(Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩⟩,?_⟩
      have e : f (Real.sqrt (1/2)) = 1/8 := by norm_num [f,exposureCoord,Real.sq_sqrt]
      change edgeDeficit (f _) < (12/5)*f _
      rw [e]
      linarith [pulse_mid_strict.2]
  rw [intervalIntegral.integral_const_mul,exposure_mean] at hL hU
  have hg : IntervalIntegrable g volume 0 1 := gc.intervalIntegrable _ _
  unfold concretePulse
  rw [intervalIntegral.integral_sub intervalIntegrable_const hg]
  constructor <;> norm_num [intervalIntegral.integral_const] at * <;> linarith

#print axioms charge_from_preparation
#print axioms ring_sum_invariant
#print axioms only_light_pair
#print axioms pulse_point_bounds
#print axioms pulse_bounds_integrated
end
end SAQG.Causal
