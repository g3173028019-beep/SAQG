import Dynamics.Section16PoleOnset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Fixed-endpoint primitives and calibrated load derivatives of the
original same-window comparison (§31, `three:compare` and `three:derivative`).
The moving lower edge is differentiated only within its stated window. -/
namespace SAQG.Full.Dynamics.Section31
open Set Filter MeasureTheory Function
open scoped Topology
noncomputable section
set_option maxHeartbeats 950000

def matterVelocity (s y : ℝ) : ℝ := Real.sqrt (1-4*y/s)

theorem matterVelocity_pos (s y : ℝ) (S : 0<s) (Y : 4*y<s) :
    0<matterVelocity s y :=
  Real.sqrt_pos.2 (sub_pos.2 ((div_lt_iff₀ S).2 (by simpa using Y)))

theorem matterVelocity_hasDerivAt (s y : ℝ) (S : 0<s) (Y : 4*y<s) :
    HasDerivAt (matterVelocity s) (-2/(s*matterVelocity s y)) y := by
  have h : 0<1-4*y/s := sub_pos.2 ((div_lt_iff₀ S).2 (by simpa using Y))
  have D : HasDerivAt (fun t=>1-4*t/s) (-(4/s)) y := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id y).const_mul 4).div_const s).const_sub 1
  have H := D.sqrt h.ne'
  have E : (-(4/s))/(2*matterVelocity s y)=-2/(s*matterVelocity s y) := by
    field_simp [S.ne',(matterVelocity_pos s y S Y).ne']
    ring
  change HasDerivAt (matterVelocity s) ((-(4/s))/(2*matterVelocity s y)) y at H
  rwa [E] at H

theorem bright_pole_strict_mass_derivatives (s y : ℝ) (S : 0<s) (Y : 4*y<s) :
    HasDerivAt (Section16PoleOnset.phi s) (-s*matterVelocity s y/(16*Real.pi)) y ∧
    HasDerivAt (fun v=>-s*matterVelocity s v/(16*Real.pi))
      (1/(8*Real.pi*matterVelocity s y)) y := by
  have V := matterVelocity_pos s y S Y
  have F := matterVelocity_hasDerivAt s y S Y
  have E : Section16PoleOnset.phi s =ᶠ[𝓝 y]
      fun v=>s^2/(96*Real.pi)*(matterVelocity s v)^3 := by
    have H : ∀ᶠ v : ℝ in 𝓝 y, 4*v<s :=
      (show Continuous fun v : ℝ=>4*v by fun_prop).continuousAt (Iio_mem_nhds Y)
    filter_upwards [H] with v T
    have D : 0<1-4*v/s := sub_pos.2 ((div_lt_iff₀ S).2 (by simpa only [one_mul] using T))
    have D' : (Real.sqrt (1-4*v/s))^3=(1-4*v/s)^((3:ℝ)/2) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast D.le]
      norm_num
    unfold Section16PoleOnset.phi matterVelocity
    rw [max_eq_left D.le,D']
  have J := ((F.pow 3).const_mul (s^2/(96*Real.pi))).congr_of_eventuallyEq E
  have K := (F.const_mul (-s)).div_const (16*Real.pi)
  constructor
  · convert J using 1
    norm_num [pow_two]
    field_simp [S.ne',V.ne',Real.pi_ne_zero]
    ring
  · convert K using 1
    field_simp [S.ne',V.ne',Real.pi_ne_zero]
    ring

def windowTail (g : ℝ→ℝ) (s y : ℝ) : ℝ := ∫ t in y..s/4,g t

/-- Difference-of-primitives form of the literal first-window pair
cut. The two tail integrals are integrable up to their common fixed
square-root endpoint, not asserted to be continuous there. -/
def pairWindowAtLoad (s M : ℝ) (cInv g m : ℝ→ℝ) (x : ℝ) : ℝ :=
  M/(8*Real.pi)*(windowTail (fun y=>cInv y*g y) s (m x)-x*windowTail g s (m x))

theorem pair_window_difference_of_primitives_is_literal
    (s M : ℝ) (cInv g m : ℝ→ℝ) (x : ℝ)
    (I : IntervalIntegrable g volume (m x) (s/4))
    (J : IntervalIntegrable (fun y=>cInv y*g y) volume (m x) (s/4)) :
    pairWindowAtLoad s M cInv g m x =
      M/(8*Real.pi)*(∫ y in m x..s/4,(cInv y-x)*g y) := by
  unfold pairWindowAtLoad windowTail
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub J (I.const_mul x),intervalIntegral.integral_const_mul]

/-- Exact moving-edge first derivative: the two lower-limit terms
cancel because the same matter calibration satisfies c(m(x))=x. -/
theorem pair_held_window_first_derivative
    (s M x r : ℝ) (cInv g m : ℝ→ℝ) (D : HasDerivAt m r x) (E : cInv (m x)=x)
    (H : Measurable cInv) (G : Measurable g)
    (C : ContinuousAt cInv (m x)) (F : ContinuousAt g (m x))
    (I : IntervalIntegrable g volume (m x) (s/4))
    (J : IntervalIntegrable (fun y=>cInv y*g y) volume (m x) (s/4)) :
    HasDerivAt (pairWindowAtLoad s M cInv g m)
      (-(M/(8*Real.pi))*windowTail g s (m x)) x := by
  have L : HasDerivAt (windowTail g s) (-g (m x)) (m x) :=
    intervalIntegral.integral_hasDerivAt_left I
      G.stronglyMeasurable.stronglyMeasurableAtFilter F
  have Q : HasDerivAt (windowTail (fun y=>cInv y*g y) s) (-(cInv (m x)*g (m x))) (m x) :=
    intervalIntegral.integral_hasDerivAt_left J
      (H.mul G).stronglyMeasurable.stronglyMeasurableAtFilter (C.mul F)
  have K := ((Q.comp x D).sub ((hasDerivAt_id x).mul (L.comp x D))).const_mul (M/(8*Real.pi))
  convert K using 1
  · rfl
  · simp only [E,id_eq,Function.comp_apply,one_mul]
    ring

/-- The second derivative is the actual moving lower-bound term; no
derivative of the internal eigenframe is inserted in the integrand. -/
theorem pair_held_window_second_derivative
    (s M x : ℝ) (cInv g m r : ℝ→ℝ) (D : HasDerivAt m (r x) x)
    (G : Measurable g) (F : ContinuousAt g (m x))
    (I : IntervalIntegrable g volume (m x) (s/4))
    (N : ∀ᶠ t in 𝓝 x, HasDerivAt (pairWindowAtLoad s M cInv g m)
      (-(M/(8*Real.pi))*windowTail g s (m t)) t) :
    HasDerivAt (fun t=>deriv (pairWindowAtLoad s M cInv g m) t)
      (M/(8*Real.pi)*r x*g (m x)) x := by
  have L : HasDerivAt (windowTail g s) (-g (m x)) (m x) :=
    intervalIntegral.integral_hasDerivAt_left I G.stronglyMeasurable.stronglyMeasurableAtFilter F
  have Q : HasDerivAt (fun t=>-(M/(8*Real.pi))*windowTail g s (m t))
      (M/(8*Real.pi)*r x*g (m x)) x := by
    have A := (L.comp x D).const_mul (-(M/(8*Real.pi)))
    convert A using 1
    · rfl
    · ring
  exact Q.congr_of_eventuallyEq (N.mono fun _ h=>h.deriv)

theorem bright_pole_holder_curvature (s M x : ℝ) (m r : ℝ→ℝ) (r₁ : ℝ)
    (S : 0<s) (Y : 4*m x<s) (D : HasDerivAt m (r x) x)
    (E : HasDerivAt r r₁ x) (N : ∀ᶠ t in 𝓝 x, HasDerivAt m (r t) t) :
    HasDerivAt (fun x=>deriv (fun t=>M*Section16PoleOnset.phi s (m t)) x)
      (M*r x^2/(8*Real.pi*matterVelocity s (m x))-
        (M*s*matterVelocity s (m x)/(16*Real.pi))*r₁) x := by
  have E' : ∀ᶠ t in 𝓝 x,4*m t<s :=
    ((D.continuousAt.const_mul 4) (Iio_mem_nhds Y))
  let p' := fun v : ℝ=>-s*matterVelocity s v/(16*Real.pi)
  have A : HasDerivAt p' (1/(8*Real.pi*matterVelocity s (m x))) (m x) :=
    (bright_pole_strict_mass_derivatives s (m x) S Y).2
  have B : (fun t=>deriv (fun q=>M*Section16PoleOnset.phi s (m q)) t)
      =ᶠ[𝓝 x] fun t=>M*(p' (m t)*r t) := by
    filter_upwards [E',N] with t T U
    exact (((bright_pole_strict_mass_derivatives s (m t) S T).1.comp t U).const_mul M).deriv
  have R₀ := (((A.comp x D).mul E).const_mul M).congr_of_eventuallyEq B
  convert R₀ using 1
  unfold p'
  simp only [Function.comp_apply]
  ring

/-- The displayed comparative normalization, including strictness for
a genuinely concave physical eigenvalue. -/
theorem second_load_response_exact_normalization (s M x r r' v : ℝ)
    (S : 4*x<s) (M0 : 0<M) (R : 0<r) (V : 0<v)
    (V₂ : v^2=1-4*x/s) (s0 : 0<s) (C : r'<0) :
    let k := 8*Real.pi*v/(M*r^2)
    k*(M*r^2/(8*Real.pi*v))=1 ∧
    k*(M*r^2/(8*Real.pi*v)-(M*s*v/(16*Real.pi))*r') =
      1-(s-4*x)*r'/(2*r^2) ∧
    1<1-(s-4*x)*r'/(2*r^2) := by
  intro k
  have P : 0<s-4*x := sub_pos.2 S
  have W : v*v*s=s-4*x := by
    rw [←pow_two,V₂]
    field_simp [s0.ne']
  have A : k*(M*r^2/(8*Real.pi*v))=1 := by
    unfold k
    field_simp [Real.pi_ne_zero,M0.ne',R.ne',V.ne']
  have B : k*((M*s*v/(16*Real.pi))*r')=(s-4*x)*r'/(2*r^2) := by
    calc
      _=(v*v*s)*r'/(2*r^2) := by
        unfold k
        field_simp [Real.pi_ne_zero,M0.ne',R.ne']
        ring
      _=_ := by rw [W]
  refine ⟨A,?_,?_⟩
  · rw [mul_sub,A,B]
  · have N : (s-4*x)*r'/(2*r^2)<0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg P C) (by positivity)
    linarith

#print axioms matterVelocity_hasDerivAt
#print axioms bright_pole_strict_mass_derivatives
#print axioms pair_window_difference_of_primitives_is_literal
#print axioms pair_held_window_first_derivative
#print axioms pair_held_window_second_derivative
#print axioms bright_pole_holder_curvature
#print axioms second_load_response_exact_normalization

end
end SAQG.Full.Dynamics.Section31
