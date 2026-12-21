import Quantum.RailLegendre
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Direct join of the original clock Lagrangian's canonical velocity
derivative and its exact quiet-shifted Legendre transformation. -/
noncomputable section
set_option autoImplicit false
namespace SAQG.Quantum.Section07

def originalRailMomentum (I ν v : ℝ) : ℝ :=
  I*v/Real.sqrt (1-(v/ν)^2)

def originalClockDensity (I ν Hg K Er ω βdot : ℝ) : ℝ :=
  -Hg-Er+(βdot+ω)*K+railLagr I ν (βdot+ω)

theorem original_primal_rail_derivative (I ν v : ℝ) (hν : 0<ν) (hv : |v|<ν) :
    HasDerivAt (railLagr I ν) (originalRailMomentum I ν v) v := by
  have hRatio : |v/ν|<1 := by
    rw [abs_div,abs_of_pos hν,div_lt_iff₀ hν,one_mul]
    exact hv
  have hSq : (v/ν)^2<1 := by
    have ha : |v/ν| < |(1:ℝ)| := by simpa using hRatio
    simpa using (sq_lt_sq.mpr ha)
  have hs : 0<1-(v/ν)^2 := sub_pos.mpr hSq
  have h1 : HasDerivAt (fun v : ℝ=>v/ν) (1/ν) v := (hasDerivAt_id v).div_const ν
  have hSqD : HasDerivAt (fun x : ℝ=>(x/ν)^2) (2*(v/ν)*(1/ν)) v := by
    simpa using! h1.pow 2
  have h2 := (((hSqD.const_sub (1:ℝ)).sqrt hs.ne').const_sub (1:ℝ))
  have h : HasDerivAt (railLagr I ν)
      (I*ν^2*(-(-(2*(v/ν)*(1/ν))/(2*Real.sqrt (1-(v/ν)^2))))) v :=
    HasDerivAt.const_mul (I*ν^2) h2
  have hEq :
      I*ν^2*(-(-(2*(v/ν)*(1/ν))/(2*Real.sqrt (1-(v/ν)^2))))=
        originalRailMomentum I ν v := by
    unfold originalRailMomentum
    field_simp [hν.ne',(Real.sqrt_pos.mpr hs).ne']
  rw [hEq] at h
  exact h

theorem original_clock_canonical_velocity_derivative
    (I ν Hg K Er ω βdot : ℝ) (hν : 0<ν) (hv : |βdot+ω|<ν) :
    HasDerivAt (originalClockDensity I ν Hg K Er ω)
      (K+originalRailMomentum I ν (βdot+ω)) βdot := by
  have hvd : HasDerivAt (fun w : ℝ=>w+ω) 1 βdot := (hasDerivAt_id βdot).add_const ω
  have h := (original_primal_rail_derivative I ν (βdot+ω) hν hv).comp βdot hvd
  have hd₀ : HasDerivAt (fun w=>-Hg-Er+(w+ω)*K) K βdot := by
    simpa only [one_mul] using ((hvd.mul_const K).const_add (-Hg-Er))
  have hd₁ : HasDerivAt (fun w=>railLagr I ν (w+ω)) (originalRailMomentum I ν (βdot+ω)) βdot := by
    simpa only [mul_one,Function.comp_def] using h
  exact HasDerivAt.add hd₀ hd₁

theorem original_clock_momentum_inverse (I ν D : ℝ) (hI : 0<I) (hν : 0<ν) :
    originalRailMomentum I ν (railRate I ν D)=D := by
  let S := Real.sqrt (1+D^2/(I^2*ν^2))
  have hS : 0<S := Real.sqrt_pos.mpr (by positivity)
  have hSsq : S^2=1+D^2/(I^2*ν^2) := Real.sq_sqrt (by positivity)
  have hs : 1-(D/(I*S)/ν)^2=(S⁻¹)^2 := by
    field_simp [hI.ne',hν.ne',hS.ne']
    have hh := congrArg (fun z : ℝ=> z*(I^2*ν^2)) hSsq
    field_simp [hI.ne',hν.ne'] at hh
    nlinarith only [hh]
  unfold originalRailMomentum railRate
  change I*(D/(I*S))/Real.sqrt (1-(D/(I*S)/ν)^2)=D
  rw [hs,Real.sqrt_sq (inv_nonneg.mpr hS.le)]
  field_simp [hI.ne',hS.ne']

theorem original_clock_canonical_legendre_transform
    (I ν Hg K Er ω P : ℝ) (hI : 0<I) (hν : 0<ν) :
    let βdot := railRate I ν (P-K)-ω
    HasDerivAt (originalClockDensity I ν Hg K Er ω) P βdot ∧
      P*βdot-originalClockDensity I ν Hg K Er ω βdot=Hg+Er+railCost I ν (P-K)-P*ω := by
  dsimp only
  have hsum : railRate I ν (P-K)-ω+ω=railRate I ν (P-K) := sub_add_cancel _ _
  have hv : |railRate I ν (P-K)-ω+ω|<ν := by rw [hsum]; exact rail_rate_subluminal I ν (P-K) hI hν
  have hp := original_clock_canonical_velocity_derivative I ν Hg K Er ω _ hν hv
  rw [hsum,original_clock_momentum_inverse I ν (P-K) hI hν] at hp
  have hP : K+(P-K)=P := by ring
  rw [hP] at hp
  refine ⟨hp,?_⟩
  unfold originalClockDensity
  rw [hsum,←rail_legendre_attains I ν (P-K) hI hν]
  ring

#print axioms original_primal_rail_derivative
#print axioms original_clock_canonical_velocity_derivative
#print axioms original_clock_canonical_legendre_transform
end SAQG.Quantum.Section07
