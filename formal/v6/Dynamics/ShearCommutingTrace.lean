import Dynamics.ShearCommutingTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Written d²/duda commuting trace identity, with the original four
preparations before any spectral modeling. This is a finite diagonal
trace, not a Fréchet derivative claim for arbitrary noncommuting loads. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 460000

def commutingTracePrimitive (y : ℝ) : ℝ := y*Real.log y

private theorem commuting_trace_primitive_deriv {y : ℝ} (Y : 0<y) :
    HasDerivAt commutingTracePrimitive (Real.log y+1) y := by
  have H := (hasDerivAt_id y).mul (Real.hasDerivAt_log Y.ne')
  change HasDerivAt (fun y => y*Real.log y) (1*Real.log y+y*y⁻¹) y at H
  rw [one_mul,mul_inv_cancel₀ Y.ne'] at H
  exact H

private theorem inverse_load_integral_log {y a : ℝ} (Y : 0<y) (A : 0≤a) :
    (∫ u in (0:ℝ)..a,(y+u)⁻¹)=Real.log (y+a)-Real.log y := by
  have C : ContinuousOn (fun u => (y+u)⁻¹) (Icc (0:ℝ) a) := by
    have h : Continuous (fun u : ℝ => y+u) := by fun_prop
    exact h.continuousOn.inv₀ (fun u U => (add_pos_of_pos_of_nonneg Y U.1).ne')
  have D (u : ℝ) (U : u∈uIcc (0:ℝ) a) :
      HasDerivAt (fun u => Real.log (y+u)) ((y+u)⁻¹) u := by
    rw [uIcc_of_le A] at U
    have L : HasDerivAt (fun t : ℝ => y+t) 1 u := (hasDerivAt_id u).const_add y
    have H := (Real.hasDerivAt_log (add_pos_of_pos_of_nonneg Y U.1).ne').comp u L
    simpa only [Function.comp_def,mul_one] using H
  simpa only [add_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt D (C.intervalIntegrable_of_Icc A)

private theorem log_load_integral_primitive {y a : ℝ} (Y : 0<y) (A : 0≤a) :
    (∫ u in (0:ℝ)..a,Real.log (y+u)+1)=commutingTracePrimitive (y+a)-commutingTracePrimitive y := by
  have C : ContinuousOn (fun u => Real.log (y+u)+1) (Icc (0:ℝ) a) := by
    have h : Continuous (fun u : ℝ => y+u) := by fun_prop
    have L : ContinuousOn (fun u : ℝ => y+u) (Icc 0 a) := h.continuousOn
    exact (L.log (fun u U => (add_pos_of_pos_of_nonneg Y U.1).ne')).add continuousOn_const
  have D (u : ℝ) (U : u∈uIcc (0:ℝ) a) :
      HasDerivAt (fun u => commutingTracePrimitive (y+u)) (Real.log (y+u)+1) u := by
    rw [uIcc_of_le A] at U
    have L : HasDerivAt (fun t : ℝ => y+t) 1 u := (hasDerivAt_id u).const_add y
    have H := (commuting_trace_primitive_deriv (add_pos_of_pos_of_nonneg Y U.1)).comp u L
    simpa only [Function.comp_def,mul_one] using H
  simpa only [add_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt D (C.intervalIntegrable_of_Icc A)

theorem commuting_load_rectangle_trace_difference {y a b : ℝ}
    (Y : 0<y) (A : 0≤a) (B : 0≤b) :
    (∫ q, (y+q.1+q.2)⁻¹ ∂exposureMeasure a b) =
      commutingTracePrimitive (y+a+b)+commutingTracePrimitive y-
        commutingTracePrimitive (y+a)-commutingTracePrimitive (y+b) := by
  have hI : Integrable (fun q : ℝ×ℝ => (y+q.1+q.2)⁻¹) (exposureMeasure a b) := by
    let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
    refine (integrable_const y⁻¹).mono' (by fun_prop) ?_
    filter_upwards [exposure_support_inner a b] with q H
    have L : y≤y+q.1+q.2 := by linarith [H.1.1,H.2.1]
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.2 (Y.trans_le L))]
    exact inv_anti₀ Y L
  unfold exposureMeasure at *
  rw [integral_prod _ hI]
  have E : (fun u : ℝ => ∫ v in Ioc (0:ℝ) b,(y+u+v)⁻¹)=ᵐ[volume.restrict (Ioc (0:ℝ) a)]
      fun u => (Real.log (y+b+u)+1)-(Real.log (y+u)+1) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) a))] with u U
    rw [← intervalIntegral.integral_of_le B,inverse_load_integral_log (add_pos Y U.1) B]
    rw [show y+u+b=y+b+u by ring]
    ring
  rw [integral_congr_ae E,← intervalIntegral.integral_of_le A]
  have H (d : ℝ) (D : 0<d) : IntervalIntegrable (fun u => Real.log (d+u)+1) volume 0 a :=
    ((show Continuous (fun u : ℝ => d+u) from by fun_prop).continuousOn.log
      (fun u (U : u∈Icc (0:ℝ) a) => (add_pos_of_pos_of_nonneg D U.1).ne') |>.add
        continuousOn_const).intervalIntegrable_of_Icc A
  rw [intervalIntegral.integral_sub (H (y+b) (add_pos_of_pos_of_nonneg Y B)) (H y Y),
    log_load_integral_primitive (add_pos_of_pos_of_nonneg Y B) A,log_load_integral_primitive Y A,
    show (y+b+a)=(y+a+b) by ring]
  ring

variable {ι : Type*} [Fintype ι]

theorem actual_commuting_guideJ_trace_difference (m : ι→ℝ) (x a b : ℝ)
    (A : 0≤a) (B : 0≤b) (M : ∀ i,0<m i+x) :
    commutingGuideJ m x a b =
      (1/(8*Real.pi))*∑ i,
        (commutingTracePrimitive (m i+x+a+b)+commutingTracePrimitive (m i+x)-
          commutingTracePrimitive (m i+x+a)-commutingTracePrimitive (m i+x+b)) := by
  unfold commutingGuideJ
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold commutingControlMass
  exact commuting_load_rectangle_trace_difference (M i) A B

#print axioms commuting_load_rectangle_trace_difference
#print axioms actual_commuting_guideJ_trace_difference
end
end SAQG.Full.Dynamics
