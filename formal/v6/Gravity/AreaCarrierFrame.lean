import Gravity.AreaCarrierMaterialStress
import Gravity.AreaCarrierStrength
import Mathlib.Tactic.LinearCombination

/-! Original proper screen measure, true determinant variation and measured
Ricci inversion in one chain. Dominant energy is checked for every future
timelike observer in the resolved axial frame, including nonzero transverse
observer components (they do not couple to this axial stress). -/
open Matrix
open scoped Matrix
noncomputable section
namespace SAQG.Gravity.AreaCarrier
set_option maxHeartbeats 1600000

def carrierAxialV (b : ℝ) : CarrierVec 4 := ![1,b,0,0]
def carrierAxialE (c : ℝ) : CarrierVec 4 := ![0,c,0,0]

def carrierLowerOrthonormal (W : Cov4) : Cov4 :=
  fun i j => (axialMetric i i)*W i j*(axialMetric j j)

theorem actual_axial_raised_and_lowered_material_stress (r b c : ℝ) :
    carrierLowerOrthonormal (actualCarrierDensitizedStress r (carrierAxialV b) (carrierAxialE c))=
      axialStressCov r (r*b) (r*(b^2-c^2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [carrierLowerOrthonormal,actualCarrierDensitizedStress,carrierAxialV,carrierAxialE,
      axialMetric,axialStressCov,pow_two]

/-- Same screened congruence supplies both the density `T n₀ λ/D` used
by the actual action variation and the independently oriented count
`n₀/D_screen`. Ricci hypotheses are only the original local metric law
with this same tensor and any measured other/support stress. -/
theorem original_actual_measured_screen_strength
    (F T n₀ lam b c : ℝ) (J : CarrierMat 3) (Ric other : Cov4)
    (hF : 0<F) (hT : 0<T) (hn : 0<n₀) (hl : 0<lam) (hc : 0<c)
    (h0 : J 0 0=lam*c) (h1 : J 1 0=0) (h2 : J 2 0=0) (hD : 0<carrierSpatialJacobian J)
    (law : sourceMetricLaw F Ric (carrierLowerOrthonormal (actualCarrierDensitizedStress
      (actualCarrierDensitizedEnergy T n₀ lam (carrierSpatialJacobian J)) (carrierAxialV b) (carrierAxialE c))) other) :
    let R := reducedRicci F Ric other
    let D := (screenRicciRead R)^2-nullPlusRead R*nullMinusRead R
    let τ := T*actualScreenCrossingCount n₀ (carrierScreenJacobian J)
    0<D ∧ (2*F)^2*D=τ^2 ∧ F=τ/(2*Real.sqrt D) := by
  intro R D τ
  obtain ⟨hS,hr⟩ := actual_spatial_screen_flux_density J T n₀ lam c h0 h1 h2 hl hc hD
  have ht : 0<τ := mul_pos hT (div_pos hn hS)
  have he : actualCarrierDensitizedEnergy T n₀ lam (carrierSpatialJacobian J)=τ/c :=
    (eq_div_iff hc.ne').mpr hr
  rw [actual_axial_raised_and_lowered_material_stress,he] at law
  exact original_area_carrier_absolute_strength F τ b c hF ht hc Ric other law

/-- True positive cone calculation for observation of the rank-two tensor.
`t` and `x` are the ordinary observer's time and axial components; every
future timelike observer satisfies `|x|<t`.  The current has no transverse
components, and `|j|≤energy` is exactly its future causal condition. -/
theorem original_carrier_observer_energy_current (r b c t x : ℝ)
    (hr : 0≤r) (hP : |b+c|≤1) (hM : |b-c|≤1) (hO : |x|<t) :
    let energy := r*(t-b*x)
    let current := r*(b*t-(b^2-c^2)*x)
    0≤energy ∧ |current|≤energy := by
  intro energy current
  let ap := r/2*(t-(b-c)*x)
  let am := r/2*(t-(b+c)*x)
  have hb (s : ℝ) (hs : |s|≤1) : 0≤t-s*x := by
    have hq : s*x≤|x| := calc
      s*x≤|s * x| := le_abs_self _
      _=|s| * |x| := abs_mul _ _
      _≤1 * |x| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _=|x| := one_mul _
    linarith only [hq,hO]
  have hap : 0≤ap := mul_nonneg (by positivity) (hb _ hM)
  have ham : 0≤am := mul_nonneg (by positivity) (hb _ hP)
  have he : energy=ap+am := by unfold energy ap am; ring
  have hj : current=ap*(b+c)+am*(b-c) := by unfold current ap am; ring
  rw [he,hj]
  refine ⟨add_nonneg hap ham,(abs_add_le _ _).trans ?_⟩
  rw [abs_mul ap (b+c),abs_mul am (b-c),abs_of_nonneg hap,abs_of_nonneg ham]
  exact add_le_add (mul_le_of_le_one_right hap hP) (mul_le_of_le_one_right ham hM)

/-- On the domain where the naive isolated inversion is real, its bias
has the opposite sign to the determinant excess already computed for the
actual unresolved mixture. -/
theorem original_mixture_inferred_strength_bias (F τ D : ℝ) (hF : 0<F) (hτ : 0<τ) (hD : 0<D) :
    let naive := τ/(2*Real.sqrt D)
    (naive<F ↔ τ^2<(2*F)^2*D) ∧ (F<naive ↔ (2*F)^2*D<τ^2) := by
  intro naive
  have hp : 0<2*Real.sqrt D := by positivity
  have hq : 0≤F*(2*Real.sqrt D) := (mul_pos hF hp).le
  have hs : (F*(2*Real.sqrt D))^2=(2*F)^2*D := by
    rw [show F*(2*Real.sqrt D)=(2*F)*Real.sqrt D by ring,mul_pow,Real.sq_sqrt hD.le]
  unfold naive
  constructor
  · calc
      _ ↔ τ<F*(2*Real.sqrt D) := div_lt_iff₀ hp
      _ ↔ τ^2<(F*(2*Real.sqrt D))^2 := (sq_lt_sq₀ hτ.le hq).symm
      _ ↔ _ := by rw [hs]
  · calc
      _ ↔ F*(2*Real.sqrt D)<τ := lt_div_iff₀ hp
      _ ↔ (F*(2*Real.sqrt D))^2<τ^2 := (sq_lt_sq₀ hq hτ.le).symm
      _ ↔ _ := by rw [hs]

#print axioms actual_axial_raised_and_lowered_material_stress
#print axioms original_actual_measured_screen_strength
#print axioms original_carrier_observer_energy_current
#print axioms original_mixture_inferred_strength_bias
end SAQG.Gravity.AreaCarrier
