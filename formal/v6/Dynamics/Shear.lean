import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
*The dynamics of shared area*, §15.3 (dsp:form), pin 45f0de4.
This module treats the stated positive physical shear measure as preparation
data. The independent postulate assigning pair frequencies is not inferred
from the measured guide work. The spacing/full continuum spectrum construction
and domain questions are separate from the fixed-source minimization checked here.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SAQG.Full.Dynamics

def transverseAt (z h s : ℝ) := -(z*h)/(s+z)
def heldLocal (z h s g : ℝ) := z*(h+g)^2+s*g^2
def shearKernelLocal (z h s : ℝ) := (z*s/(s+z))*h^2

/-- Pointwise exact positive decomposition of held shear and actual restoring energy. -/
theorem held_complete_square (z h s g : ℝ) (hs : 0 < s) (hz : 0 ≤ z) :
    heldLocal z h s g =
      shearKernelLocal z h s + (s+z)*(g-transverseAt z h s)^2 := by
  have hse : s+z ≠ 0 := by positivity
  unfold heldLocal shearKernelLocal transverseAt
  field_simp
  ring

/-- No second vacuum contribution is introduced. μ is exactly the measure
of the positive shear realization, with no duplication by finite support fields. -/
structure PositiveShearMeasure where
  mu : Measure ℝ
  finite : IsFiniteMeasure mu
  minGap : ℝ
  gap_pos : 0 < minGap
  gap : ∀ᵐ s ∂mu, minGap ≤ s

def PositiveShearMeasure.action (P : PositiveShearMeasure) (z h : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ s, heldLocal z h s (g s) ∂P.mu

def PositiveShearMeasure.response (P : PositiveShearMeasure) (z : ℝ) : ℝ :=
  ∫ s, s/(s+z) ∂P.mu

theorem OptimalRelativeBound (z h s : ℝ) (hz : 0 ≤ z) (hs : 0 < s) :
    |transverseAt z h s| ≤ |h| := by
  unfold transverseAt
  rw [abs_div, abs_neg, abs_mul, abs_of_nonneg hz, abs_of_pos (by positivity : 0 < s+z)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hs.le (abs_nonneg h)]

theorem shearKernel_integrable (P : PositiveShearMeasure) (z h : ℝ) (hz : 0 ≤ z) :
    Integrable (fun s => shearKernelLocal z h s) P.mu := by
  let _ := P.finite
  have hm : Measurable (fun s => shearKernelLocal z h s) := by
    unfold shearKernelLocal
    fun_prop
  refine (integrable_const (z*h^2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [P.gap] with s hs
  have hsp : 0 < s := P.gap_pos.trans_le hs
  have hsz : 0 < s+z := by positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold shearKernelLocal; positivity)]
  unfold shearKernelLocal
  have H : z*s/(s+z) ≤ z := (div_le_iff₀ hsz).2 (by nlinarith [mul_nonneg hz hz])
  exact mul_le_mul_of_nonneg_right H (sq_nonneg h)

/-- The optimal displacement is admissible in the positive dynamical
quadratic form, with no moment assumption on ∫s dμ (which diverges in §15.3). -/
theorem optimal_integrable (P : PositiveShearMeasure) (z h : ℝ) (hz : 0 ≤ z) :
    Integrable (fun s => heldLocal z h s (transverseAt z h s)) P.mu := by
  refine (shearKernel_integrable P z h hz).congr ?_
  filter_upwards [P.gap] with s hs
  rw [held_complete_square _ _ _ _ (P.gap_pos.trans_le hs) hz]
  simp

theorem optimal_action (P : PositiveShearMeasure) (z h : ℝ) (hz : 0 ≤ z) :
    P.action z h (transverseAt z h) = z*(P.response z)*h^2 := by
  unfold PositiveShearMeasure.action
  calc
    _ = ∫ s, shearKernelLocal z h s ∂P.mu := by
      refine integral_congr_ae ?_
      filter_upwards [P.gap] with s hs
      rw [held_complete_square _ _ _ _ (P.gap_pos.trans_le hs) hz]
      simp
    _ = _ := by
      unfold shearKernelLocal PositiveShearMeasure.response
      rw [← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [mul_div_assoc]

/-- Compare against every admissible g, not only constant modes or a test
grid. This is the actual fixed-source variational principle in dsp:form. -/
theorem optimal_preparation (P : PositiveShearMeasure) (z h : ℝ) (hz : 0 ≤ z)
    (g : ℝ → ℝ) (hg : Integrable (fun s => heldLocal z h s (g s)) P.mu) :
    z*P.response z*h^2 ≤ P.action z h g := by
  rw [← optimal_action P z h hz]
  unfold PositiveShearMeasure.action
  apply integral_mono_ae (optimal_integrable P z h hz) hg
  filter_upwards [P.gap] with s hs
  have hsp := P.gap_pos.trans_le hs
  rw [held_complete_square _ _ _ (g s) hsp hz,
      held_complete_square _ _ _ (transverseAt z h s) hsp hz]
  simp only [sub_self,pow_two,mul_zero,add_zero]
  have hnice : 0 ≤ (s+z)*(g s-transverseAt z h s)*(g s-transverseAt z h s) := by
    rw [mul_assoc]
    exact mul_nonneg (le_of_lt (by linarith : 0 < s+z)) (mul_self_nonneg _)
  linarith

/-- Equality holds exactly when the square vanishes μ-almost everywhere
(hence g is unique in the physical L² equivalence class). -/
theorem optimal_unique (P : PositiveShearMeasure) (z h : ℝ) (hz : 0 ≤ z)
    (g : ℝ → ℝ) (hg : Integrable (fun s => heldLocal z h s (g s)) P.mu)
    (he : P.action z h g = z*P.response z*h^2) :
    g =ᵐ[P.mu] transverseAt z h := by
  let d := fun s => heldLocal z h s (g s) - shearKernelLocal z h s
  have hI : Integrable d P.mu := hg.sub (shearKernel_integrable P z h hz)
  have hp : 0 ≤ᵐ[P.mu] d := by
    filter_upwards [P.gap] with s hs
    unfold d
    rw [held_complete_square _ _ _ _ (P.gap_pos.trans_le hs) hz,add_sub_cancel_left]
    exact mul_nonneg (add_nonneg (P.gap_pos.trans_le hs).le hz) (sq_nonneg _)
  have hi : (∫ s, d s ∂P.mu) = 0 := by
    unfold d
    rw [integral_sub hg (shearKernel_integrable P z h hz)]
    change P.action z h g - (∫ s, shearKernelLocal z h s ∂P.mu) = 0
    rw [he]
    have H : (∫ s, shearKernelLocal z h s ∂P.mu) = z*P.response z*h^2 := by
      unfold shearKernelLocal PositiveShearMeasure.response
      rw [← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [mul_div_assoc]
    rw [H,sub_self]
  have hz0 := (integral_eq_zero_iff_of_nonneg_ae hp hI).1 hi
  filter_upwards [hz0,P.gap] with s hd hs
  have hsp := P.gap_pos.trans_le hs
  change d s = 0 at hd
  unfold d at hd
  rw [held_complete_square _ _ _ _ hsp hz,add_sub_cancel_left] at hd
  have hsz : s+z ≠ 0 := (by positivity : 0 < s+z).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (mul_eq_zero.mp hd |>.resolve_left hsz))


#print axioms optimal_unique
#print axioms optimal_preparation

end SAQG.Full.Dynamics
