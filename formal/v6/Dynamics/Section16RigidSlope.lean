import Dynamics.Section16Reciprocal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The source's same-static rigid reference, with its first two
derivatives derived from its actual improper integral. -/
namespace SAQG.Full.Dynamics.Section16RigidSlope
open MeasureTheory Set Filter Section16Reciprocal
open scoped Topology Interval
noncomputable section
set_option maxHeartbeats 950000

def gSlope (a b w : ℝ) : ℝ :=
  - (a*b*(2*w+a+b))/(w*(w+a)*(w+b)*(w+a+b))

theorem literal_gap_log_derivative (a b w : ℝ) (ha : 0<a) (hb : 0<b) (hw : 0<w) :
    HasDerivAt (g a b) (gSlope a b w) w := by
  have H (c : ℝ) (hh : 0<w+c) :
      HasDerivAt (fun t => Real.log (t+c)) (w+c)⁻¹ w := by
    convert (Real.hasDerivAt_log hh.ne').comp w ((hasDerivAt_id w).add_const c) using 1
    · rfl
    · ring
  have D := (((H a (by positivity)).add (H b (by positivity))).sub
    (H 0 (by simpa))).sub (H (a+b) (by positivity))
  have E : (fun t : ℝ=>g a b t) =ᶠ[𝓝 w]
      (fun t => Real.log (t+a)+Real.log (t+b)-Real.log (t+0)-Real.log (t+(a+b))) := by
    filter_upwards [Ioi_mem_nhds hw] with t ht
    have hT : 0<t := ht
    have hA : 0<t+a := by positivity
    have hB : 0<t+b := by positivity
    have hAB : 0<t+a+b := by positivity
    rw [g,Real.log_div (mul_ne_zero hA.ne' hB.ne') (mul_ne_zero hT.ne' hAB.ne'),
      Real.log_mul hA.ne' hB.ne',Real.log_mul hT.ne' hAB.ne',add_zero,← add_assoc]
    ring
  have D' := D.congr_of_eventuallyEq E
  convert D' using 1
  unfold gSlope
  have hA : 0<w+a := by positivity
  have hB : 0<w+b := by positivity
  have hAB : 0<w+a+b := by positivity
  field_simp [hw.ne',hA.ne',hB.ne',hAB.ne',show w+(a+b)≠0 by linarith]
  ring

theorem literal_gap_log_derivative_neg (a b w : ℝ) (ha : 0<a) (hb : 0<b) (hw : 0<w) :
    gSlope a b w<0 := by
  unfold gSlope
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

theorem g_tail_integrable (a b w : ℝ) (ha : 0<a) (hb : 0<b) (hw : 0<w) :
    IntegrableOn (g a b) (Ioi w) := by
  have hI := (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hw).const_mul (a*b)
  refine hI.mono' ((show Measurable (g a b) by unfold g; fun_prop).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=w))] with t ht
  have hT := hw.trans (mem_Ioi.1 ht)
  have hP : 0<t*(t+a+b) := by positivity
  rw [Real.norm_of_nonneg (g_positive a b t ha hb hT).le,g,g_literal_positive_argument a b t ha hb hT]
  rw [Real.rpow_neg hT.le,Real.rpow_two]
  have H := Real.log_le_sub_one_of_pos (show 0<1+a*b/(t*(t+a+b)) by positivity)
  have HH : a*b/(t*(t+a+b))≤a*b*(t^2)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (mul_nonneg ha.le hb.le) (by positivity)
    calc
      t^2=t*t := by ring
      _≤ t*(t+a+b) := mul_le_mul_of_nonneg_left (by linarith) hT.le
  linarith only [H,HH]

def rigidTail (a b w : ℝ) : ℝ := ∫ l in Ioi w, g a b l

theorem rigidTail_derivative (a b w : ℝ) (ha : 0<a) (hb : 0<b) (hw : 0<w) :
    HasDerivAt (rigidTail a b) (-g a b w) w := by
  have hC := (literal_gap_log_derivative a b w ha hb hw).continuousAt
  have hM : Measurable (g a b) := by unfold g; fun_prop
  have HI := intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable (g a b) volume w w from ⟨by simp,by simp⟩) hM.aestronglyMeasurable.stronglyMeasurableAtFilter hC
  have H := (HI.const_sub (rigidTail a b w))
  refine H.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hw] with t ht
  have h := intervalIntegral.integral_Ioi_sub_Ioi'
    (g_tail_integrable a b w ha hb hw) (g_tail_integrable a b t ha hb ht)
  change rigidTail a b w-rigidTail a b t=∫ y in w..t, g a b y at h
  linarith only [h]

def rigidReference (a b C y₀ x : ℝ) := C*rigidTail a b (x+y₀)

theorem rigidReference_printed_integral (a b C y₀ x : ℝ) :
    rigidReference a b C y₀ x=
      C*(∫ l in Ioi (0:ℝ), g a b (x+y₀+l)) := by
  let w := x+y₀
  have Hset : (fun l : ℝ=>l+w) '' Ioi 0=Ioi w := by
    ext l
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact lt_add_of_pos_left w (mem_Ioi.1 hu)
    · intro hl
      exact ⟨l-w,mem_Ioi.2 (sub_pos.2 (mem_Ioi.1 hl)),sub_add_cancel _ _⟩
  have HD (l : ℝ) (_ : l ∈ Ioi 0) :
      HasDerivWithinAt (fun v : ℝ=>v+w) 1 (Ioi 0) l :=
    ((hasDerivAt_id l).add_const w).hasDerivWithinAt
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi HD
    (add_left_injective w).injOn (g a b)
  rw [Hset] at H
  change C*(∫ l in Ioi w, g a b l)=C*(∫ l in Ioi (0:ℝ), g a b (w+l))
  congr 1
  simpa only [abs_one,one_smul,add_comm] using H

theorem rigidReference_first (a b C y₀ x : ℝ) (ha : 0<a) (hb : 0<b) (hx : 0<x+y₀) :
    HasDerivAt (rigidReference a b C y₀) (-C*g a b (x+y₀)) x := by
  have H := ((rigidTail_derivative a b (x+y₀) ha hb hx).comp x
    ((hasDerivAt_id x).add_const y₀)).const_mul C
  change HasDerivAt (fun t=>C*rigidTail a b (t+y₀)) _ x
  simpa only [Function.comp_def,id_eq,mul_one,mul_neg,neg_mul] using H

theorem rigidReference_second (a b C y₀ x : ℝ) (ha : 0<a) (hb : 0<b) (hx : 0<x+y₀) :
    HasDerivAt (deriv (rigidReference a b C y₀)) (-C*gSlope a b (x+y₀)) x := by
  have H := ((literal_gap_log_derivative a b (x+y₀) ha hb hx).comp x
    ((hasDerivAt_id x).add_const y₀)).const_mul (-C)
  have H' : HasDerivAt (fun t=> -C*g a b (t+y₀)) (-C*gSlope a b (x+y₀)) x := by
    simpa only [Function.comp_def,id_eq,mul_one] using H
  refine H'.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show -y₀<x by linarith)] with t ht
  exact (rigidReference_first a b C y₀ t ha hb (by linarith [mem_Ioi.1 ht])).deriv

#print axioms literal_gap_log_derivative
#print axioms rigidReference_printed_integral
#print axioms rigidReference_first
#print axioms rigidReference_second
end
end SAQG.Full.Dynamics.Section16RigidSlope
