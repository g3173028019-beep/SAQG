import Causal.Section10GeneratorRegistration
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! §10.4 separately detectable live cap. The ordered differential
operator is computed in the actual polar coordinates before reading
its positive square-root mode and gap. -/
open MeasureTheory
namespace SAQG.Causal.Section10
set_option autoImplicit false
noncomputable section

def liveScaleEnergy (ħ Ω x y l : ℝ) : ℝ :=
  (ħ*Ω)/2 * (Real.exp l*x + Real.exp (-l)*y)

theorem original_live_cap_scale_minimum (ħ Ω x y : ℝ)
    (hħ : 0<ħ) (hΩ : 0<Ω) (hx : 0<x) (hy : 0<y) :
    (∀ l, ħ*Ω*Real.sqrt (x*y) ≤ liveScaleEnergy ħ Ω x y l) ∧
      ∃ l, liveScaleEnergy ħ Ω x y l=ħ*Ω*Real.sqrt (x*y) := by
  constructor
  · intro l
    let s := Real.exp l
    let a := Real.sqrt (s*x)
    let b := Real.sqrt (y/s)
    have sp : 0<s := Real.exp_pos _
    have A : a^2=s*x := Real.sq_sqrt (by positivity)
    have B : b^2=y/s := Real.sq_sqrt (by positivity)
    have C : a*b=Real.sqrt (x*y) := by
      unfold a b
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    have L : 2*Real.sqrt (x*y) ≤ s*x+y/s := by
      nlinarith only [A,B,C,sq_nonneg (a-b)]
    have W := mul_le_mul_of_nonneg_left L (show 0 ≤ ħ*Ω/2 by positivity)
    unfold liveScaleEnergy
    rw [Real.exp_neg]
    change ħ*Ω*Real.sqrt (x*y) ≤ ħ*Ω/2*(s*x+s⁻¹*y)
    rw [show s⁻¹*y=y/s by ring]
    nlinarith only [W]
  · let s := Real.sqrt (y/x)
    have sp : 0 < s := Real.sqrt_pos.2 (div_pos hy hx)
    have S : s^2=y/x := Real.sq_sqrt (by positivity)
    have sx : s*x = Real.sqrt (x*y) := by
      calc
        _ = Real.sqrt (y/x)*Real.sqrt (x^2) := by rw [Real.sqrt_sq hx.le]
        _ = Real.sqrt ((y/x)*x^2) := (Real.sqrt_mul (by positivity) _).symm
        _ = _ := by congr 1; field_simp
    have sy : y/s=s*x := by
      apply (div_eq_iff sp.ne').2
      have W := (eq_div_iff hx.ne').1 S
      nlinarith only [W]
    refine ⟨Real.log s,?_⟩
    rw [liveScaleEnergy, Real.exp_neg, Real.exp_log sp, show s⁻¹*y=y/s by ring, sy, sx]
    ring

/-- Original scalar Cartesian polar readback: g is the half density and
rψ = g(log r,φ). The angular term is separate, not suppressed. -/
def livePolarAvatar (g : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  g (Real.log r) φ

def polarLaplacian (F : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  deriv (deriv (fun x => F x φ)) r + (r⁻¹:ℝ) • deriv (fun x => F x φ) r +
    ((r^2)⁻¹:ℝ) • deriv (deriv (F r)) φ

def flatCylinderNegativeLaplacian (g : ℝ → ℝ → ℂ) (u φ : ℝ) : ℂ :=
  -deriv (deriv (fun x => g x φ)) u - deriv (deriv (g u)) φ

theorem actual_logpolar_radial_square_rule (f : ℝ → ℂ) (F : ContDiff ℝ 2 f) (r : ℝ) (h : 0<r) :
    deriv (deriv (fun x : ℝ => f (Real.log x))) r +
      (r⁻¹:ℝ) • deriv (fun x : ℝ => f (Real.log x)) r =
      ((r^2)⁻¹:ℝ) • deriv (deriv f) (Real.log r) := by
  have X {t : ℝ} (ht : 0<t) : deriv (fun x : ℝ => f (Real.log x)) t =
      t⁻¹ • deriv f (Real.log t) :=
    ((F.differentiable (by norm_num) (Real.log t)).hasDerivAt.scomp t
      (Real.hasDerivAt_log ht.ne')).deriv
  have J : deriv (fun x : ℝ => f (Real.log x)) =ᶠ[nhds r]
      fun t => t⁻¹ • deriv f (Real.log t) := by
    filter_upwards [eventually_gt_nhds h] with t ht
    exact X ht
  have C : ContDiff ℝ 1 (deriv f) := F.deriv' (n:=1)
  have L := ((C.differentiable (by norm_num) (Real.log r)).hasDerivAt.scomp r (Real.hasDerivAt_log h.ne'))
  have K := (hasDerivAt_inv h.ne').smul L
  rw [Filter.EventuallyEq.deriv_eq J,X h]
  have K' := K.deriv
  change deriv (fun t => t⁻¹ • deriv f (Real.log t)) r =
    r⁻¹ • r⁻¹ • deriv (deriv f) (Real.log r) + (-(r^2)⁻¹) • deriv f (Real.log r) at K'
  rw [K',smul_smul,smul_smul,add_assoc]
  have W : r⁻¹*r⁻¹=(r^2)⁻¹ := by field_simp
  simp [W]

theorem original_live_cap_ordered_operator_on_half_density
    (g : ℝ → ℝ → ℂ) (F : ∀ φ, ContDiff ℝ 2 (fun u => g u φ)) (u φ : ℝ) :
    -((Real.exp u)^2:ℝ) • polarLaplacian (livePolarAvatar g) (Real.exp u) φ =
      flatCylinderNegativeLaplacian g u φ := by
  have Q := actual_logpolar_radial_square_rule (fun x => g x φ) (F φ)
    (Real.exp u) (Real.exp_pos u)
  unfold polarLaplacian livePolarAvatar flatCylinderNegativeLaplacian
  rw [Q, Real.log_exp,smul_add,smul_smul,smul_smul]
  have H : -(Real.exp u^2)*(Real.exp u^2)⁻¹ = -1 := by
    rw [neg_mul,mul_inv_cancel₀ (by positivity)]
  rw [H,neg_one_smul,neg_one_smul,sub_eq_add_neg]

def liveCapModeEnergy (ħ Ω J : ℝ) (m : ℤ) : ℝ :=
  ħ*Ω*Real.sqrt (4*(J/ħ)^2+(m:ℝ)^2)

theorem original_live_cap_selection_energy (ħ Ω J : ℝ) (hħ : 0<ħ) :
    liveCapModeEnergy ħ Ω J 0 = 2*Ω*|J| := by
  simp only [liveCapModeEnergy, Int.cast_zero, zero_pow (by norm_num : (2:ℕ)≠0), add_zero]
  rw [show 4*(J/ħ)^2=(2*(J/ħ))^2 by ring,Real.sqrt_sq_eq_abs,abs_mul,
    abs_of_pos (show (0:ℝ)<2 by norm_num), abs_div,abs_of_pos hħ]
  field_simp

theorem original_live_cap_gap_recovers_charge (ħ Ω J : ℝ)
    (hħ : 0<ħ) (hΩ : 0<Ω) :
    let x := (liveCapModeEnergy ħ Ω J 1-liveCapModeEnergy ħ Ω J 0)/(ħ*Ω)
    0<x ∧ |J|=ħ*(1-x^2)/(4*x) := by
  dsimp only
  let z := 2*|J|/ħ
  have zp : 0 ≤ z := by positivity
  have ze : 4*(J/ħ)^2 = z^2 := by
    unfold z
    rw [div_pow,div_pow,mul_pow,sq_abs]
    ring
  have e : (liveCapModeEnergy ħ Ω J 1-liveCapModeEnergy ħ Ω J 0)/(ħ*Ω) =
      Real.sqrt (z^2+1)-z := by
    rw [liveCapModeEnergy,original_live_cap_selection_energy ħ Ω J hħ,ze,Int.cast_one,one_pow]
    unfold z
    field_simp
  rw [e]
  have sp := Real.sqrt_nonneg (z^2+1)
  have S := Real.sq_sqrt (show 0≤z^2+1 by positivity)
  have H : 0<Real.sqrt (z^2+1)-z := by nlinarith
  refine ⟨H,(eq_div_iff (show 4*(Real.sqrt (z^2+1)-z)≠0 by positivity)).2 ?_⟩
  have W : ħ*z=2*|J| := by unfold z; field_simp
  linear_combination ħ*S - 2*(Real.sqrt (z^2+1)-z)*W

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_live_cap_scale_minimum
#print axioms SAQG.Causal.Section10.original_live_cap_ordered_operator_on_half_density
#print axioms SAQG.Causal.Section10.original_live_cap_selection_energy
#print axioms SAQG.Causal.Section10.original_live_cap_gap_recovers_charge
