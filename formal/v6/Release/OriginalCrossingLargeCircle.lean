import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Asymptotics.Lemmas

/-! The isolated large-circle example in §§34.1: a genuine uniform
o(R⁴) bound on the unreduced amplitude suppresses its fourth-power
reduced Cauchy contour. This neither drops light cuts nor certifies
a physical amplitude's uniform bound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter Metric Asymptotics
open scoped Topology
namespace SAQG.Release.OriginalHardTransfer

def fourthReducedCircle (A : ℂ→ℂ→ℂ) (R : ℝ) (t : ℂ) : ℂ :=
  ∮ z in C((0:ℂ),R), A z t / z^5

theorem original_fourth_reduced_circle_bound (A : ℂ→ℂ→ℂ) (R eps : ℝ) (t : ℂ)
    (hR : 0<R)
    (bound : ∀ z∈sphere (0:ℂ) R,‖A z t‖≤eps*R^4) :
    ‖fourthReducedCircle A R t‖≤2*Real.pi*eps := by
  have H (z : ℂ) (hz : z∈sphere (0:ℂ) R) : ‖A z t/z^5‖≤eps/R := by
    have Z : ‖z‖=R := by simpa [mem_sphere,dist_zero_right] using hz
    rw [norm_div,norm_pow,Z]
    apply (div_le_iff₀ (pow_pos hR _)).2
    have E : eps/R*R^5=eps*R^4 := by field_simp [hR.ne']
    rw [E]
    exact bound z hz
  unfold fourthReducedCircle
  have K := circleIntegral.norm_integral_le_of_norm_le_const hR.le H
  have E : 2*Real.pi*R*(eps/R)=2*Real.pi*eps := by field_simp [hR.ne']
  exact K.trans_eq E

theorem original_uniform_fourth_reduced_large_circle_negligible
    (A : ℂ→ℂ→ℂ) (U : Set ℂ) (M : ℝ→ℝ)
    (little : M =o[atTop] (fun R : ℝ=>R^4))
    (bound : ∀ᶠ R : ℝ in atTop,∀ t∈U,∀ z∈sphere (0:ℂ) R,‖A z t‖≤M R) :
    ∀ ε>0,∀ᶠ R : ℝ in atTop,∀ t∈U,‖fourthReducedCircle A R t‖≤ε := by
  intro ε he
  have pi0 : 0<2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have η0 := div_pos he pi0
  have hR0 : ∀ᶠ R : ℝ in atTop,1≤R := eventually_ge_atTop 1
  filter_upwards [hR0,bound,little.bound η0] with R hR hB hL
  have rp : 0<R := zero_lt_one.trans_le hR
  intro t ht
  have H : ∀ z∈sphere (0:ℂ) R,‖A z t‖≤(ε/(2*Real.pi))*R^4 := by
    intro z hz
    have a := hB t ht z hz
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (pow_nonneg rp.le _)] at hL
    exact a.trans ((le_abs_self _).trans hL)
  have Eq : (2*Real.pi)*(ε/(2*Real.pi))=ε := by field_simp [pi0.ne']
  exact (original_fourth_reduced_circle_bound A R _ t rp H).trans_eq Eq

#print axioms original_fourth_reduced_circle_bound
#print axioms original_uniform_fourth_reduced_large_circle_negligible
end SAQG.Release.OriginalHardTransfer
