import Foundation.EndpointGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Finite logarithmic-area transport on the physical Hilbert space

Section "Area transport and a width experiment", lines 697–729.
The measure below is literally dx/x on the positive half-line. Its zero
extension allows a convenient whole-line real logarithm; the arbitrary
values outside the positive half-line are irrelevant almost everywhere.
The translation unitary is a surjective complex-linear isometry.
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal

namespace SAQG.Foundation.AreaHilbert

noncomputable def areaMeasure : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal x⁻¹

theorem exp_measure_preserving : MeasurePreserving Real.exp volume areaMeasure := by
  refine ⟨Real.continuous_exp.measurable, ?_⟩
  ext s hs
  have hpre : MeasurableSet (Real.exp ⁻¹' s) := Real.continuous_exp.measurable hs
  have hImage : Real.exp '' (Real.exp ⁻¹' s) = s ∩ Ioi (0:ℝ) := by
    rw [image_preimage_eq_inter_range, Real.range_exp]
  rw [Measure.map_apply Real.continuous_exp.measurable hs, areaMeasure, withDensity_apply _ hs,
    Measure.restrict_restrict hs, ← hImage]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hpre
     (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  simp only [abs_of_pos (Real.exp_pos _)]
  have hcancel (x : ℝ) : ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp x)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_inv_cancel₀ (Real.exp_pos _).ne', ENNReal.ofReal_one]
  simp_rw [hcancel]
  rw [lintegral_const, one_mul, Measure.restrict_apply_univ]

theorem log_measure_preserving : MeasurePreserving Real.log areaMeasure volume := by
  refine ⟨Real.measurable_log, ?_⟩
  rw [← exp_measure_preserving.map_eq,
    Measure.map_map Real.measurable_log Real.continuous_exp.measurable]
  simp [Function.comp_def, Real.log_exp, Measure.map_id']

theorem positive_area_ae : ∀ᵐ x : ℝ ∂areaMeasure, 0 < x := by
  rw [← exp_measure_preserving.map_eq, ae_map_iff Real.continuous_exp.measurable.aemeasurable measurableSet_Ioi]
  exact Eventually.of_forall Real.exp_pos

noncomputable abbrev LogL2 := Lp ℂ 2 (volume : Measure ℝ)
noncomputable abbrev AreaL2 := Lp ℂ 2 areaMeasure

noncomputable def toLog : AreaL2 →ₗᵢ[ℂ] LogL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ Real.exp exp_measure_preserving

noncomputable def toArea : LogL2 →ₗᵢ[ℂ] AreaL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ Real.log log_measure_preserving

theorem exp_log_ae : Real.exp ∘ Real.log =ᵐ[areaMeasure] id :=
  positive_area_ae.mono (fun _ hx => Real.exp_log hx)

theorem toLog_toArea (g : LogL2) : toLog (toArea g) = g := by
  change Lp.compMeasurePreserving Real.exp exp_measure_preserving
      (Lp.compMeasurePreserving Real.log log_measure_preserving g) = g
  rw [← Lp.compMeasurePreserving_comp_apply g log_measure_preserving exp_measure_preserving]
  have he : Real.log ∘ Real.exp = id := funext Real.log_exp
  simp [he]

theorem toArea_toLog (g : AreaL2) : toArea (toLog g) = g := by
  change Lp.compMeasurePreserving Real.log log_measure_preserving
      (Lp.compMeasurePreserving Real.exp exp_measure_preserving g) = g
  rw [← Lp.compMeasurePreserving_comp_apply g exp_measure_preserving log_measure_preserving]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving g
    (exp_measure_preserving.comp log_measure_preserving), exp_log_ae] with x h₁ h₂
  rw [h₁, Function.comp_apply, h₂]; rfl

noncomputable def logChart : AreaL2 ≃ₗᵢ[ℂ] LogL2 :=
  LinearIsometryEquiv.ofSurjective toLog fun f => ⟨toArea f, toLog_toArea f⟩

theorem shift_measure_preserving (a : ℝ) :
    MeasurePreserving (fun t : ℝ => t+a) volume volume :=
  measurePreserving_add_right volume a

noncomputable def logShift (a : ℝ) : LogL2 →ₗᵢ[ℂ] LogL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t : ℝ => t+a) (shift_measure_preserving a)

theorem logShift_add (a b : ℝ) (g : LogL2) :
    logShift a (logShift b g) = logShift (a+b) g := by
  change Lp.compMeasurePreserving _ (shift_measure_preserving a)
    (Lp.compMeasurePreserving _ (shift_measure_preserving b) g) = _
  rw [← Lp.compMeasurePreserving_comp_apply g (shift_measure_preserving b)
    (shift_measure_preserving a)]
  have he : (fun t : ℝ => t + b) ∘ (fun t : ℝ => t + a) = fun t => t+(a+b) := by
    funext t; change t+a+b = t+(a+b); exact add_assoc _ _ _
  simp only [he, logShift]; rfl

theorem logShift_zero (g : LogL2) : logShift 0 g = g := by
  change Lp.compMeasurePreserving (fun t : ℝ => t+0) (shift_measure_preserving 0) g = g
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving g (shift_measure_preserving 0)] with t h
  simpa using h

noncomputable def shiftUnitary (a : ℝ) : LogL2 ≃ₗᵢ[ℂ] LogL2 :=
  LinearIsometryEquiv.ofSurjective (logShift a) (fun f => ⟨logShift (-a) f, by
    rw [logShift_add, add_neg_cancel, logShift_zero]⟩)

/-- Positive area changes by exp a; pullback x ↦ exp(a)x preserves dx/x. -/
noncomputable def areaUnitary (a : ℝ) : AreaL2 ≃ₗᵢ[ℂ] AreaL2 :=
  logChart.trans ((shiftUnitary a).trans logChart.symm)

theorem areaUnitary_norm (a : ℝ) (g : AreaL2) : ‖areaUnitary a g‖ = ‖g‖ :=
  (areaUnitary a).norm_map g

/-- Formula in the laboratory area chart, not just abstract existence
of an isometry. -/
theorem area_scale_measure_preserving (a : ℝ) :
    MeasurePreserving (fun x : ℝ => Real.exp a * x) areaMeasure areaMeasure := by
  have h := exp_measure_preserving.comp ((shift_measure_preserving a).comp log_measure_preserving)
  apply h.congr (measurable_const.mul measurable_id)
  apply positive_area_ae.mono
  intro x hx
  simp [Function.comp_def, Real.exp_add, Real.exp_log hx, mul_comm]


theorem areaUnitary_inner (a : ℝ) (f g : AreaL2) :
    inner ℂ (areaUnitary a f) (areaUnitary a g) = inner ℂ f g :=
  (areaUnitary a).inner_map_map f g

theorem logChart_symm_eq (g : LogL2) : logChart.symm g = toArea g := by
  apply logChart.injective
  rw [logChart.apply_symm_apply]
  exact (toLog_toArea g).symm

theorem areaUnitary_formula (a : ℝ) (g : AreaL2) :
    areaUnitary a g =ᵐ[areaMeasure] fun x => g (Real.exp a*x) := by
  have hg₁ := Lp.coeFn_compMeasurePreserving g exp_measure_preserving
  have hg₂ := Lp.coeFn_compMeasurePreserving (toLog g) (shift_measure_preserving a)
  have hg₃ := Lp.coeFn_compMeasurePreserving (logShift a (toLog g)) log_measure_preserving
  have gl := log_measure_preserving.quasiMeasurePreserving.ae_eq_comp hg₂
  have gc := ((shift_measure_preserving a).comp log_measure_preserving).quasiMeasurePreserving.ae_eq_comp hg₁
  change logChart.symm (logShift a (toLog g)) =ᵐ[areaMeasure] _
  rw [logChart_symm_eq]
  filter_upwards [hg₃, gl, gc, positive_area_ae] with x h₃ h₂ h₁ hx
  rw [show toArea (logShift a (toLog g)) x = logShift a (toLog g) (Real.log x) from h₃,
      show logShift a (toLog g) (Real.log x) = toLog g (Real.log x+a) from h₂,
      show toLog g (Real.log x+a) = g (Real.exp (Real.log x+a)) from h₁,
      Real.exp_add, Real.exp_log hx, mul_comm x]

theorem areaUnitary_group (a b : ℝ) (g : AreaL2) :
    areaUnitary a (areaUnitary b g) = areaUnitary (a+b) g := by
  apply logChart.injective
  show logChart (logChart.symm (logShift a (logChart (logChart.symm (logShift b (logChart g)))))) =
    logChart (logChart.symm (logShift (a+b) (logChart g)))
  simp only [logChart.apply_symm_apply, logShift_add]

theorem areaUnitary_zero (g : AreaL2) : areaUnitary 0 g = g := by
  show logChart.symm (logShift 0 (logChart g)) = g
  rw [logShift_zero, logChart.symm_apply_apply]

/-- Translation is strongly continuous in the actual Hilbert norm. -/
theorem logShift_stronglyContinuous (g : LogL2) :
    Continuous fun a : ℝ => logShift a g := by
  let shiftMap : ℝ → C(ℝ, ℝ) := fun a => ⟨(fun t => t+a), by fun_prop⟩
  have hcont : Continuous shiftMap := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × ℝ => p.2+p.1)
    fun_prop
  exact (continuous_const : Continuous (fun _ : ℝ => g)).compMeasurePreservingLp
    hcont shift_measure_preserving (by norm_num : (2 : ℝ≥0∞) ≠ ∞)

theorem areaUnitary_stronglyContinuous (g : AreaL2) :
    Continuous fun a : ℝ => areaUnitary a g :=
  logChart.symm.continuous.comp (logShift_stronglyContinuous (logChart g))

/-- This densely represented smooth test set is invariant under the
finite unitary. "Core" here refers to the test domain; graph-norm
density for a closed generator is a further theorem. -/
def LogCore (f : LogL2) : Prop :=
  ∃ (g : ℝ → ℂ), f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g

theorem logCore_dense : Dense {f | LogCore f} :=
  Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure ℝ)) (p := 2) (by norm_num)

theorem logCore_invariant (a : ℝ) {f : LogL2} (hf : LogCore f) :
    LogCore (logShift a f) := by
  rcases hf with ⟨g, hg, hc, hs⟩
  refine ⟨fun t => g (t+a), ?_, ?_, ?_⟩
  · exact (Lp.coeFn_compMeasurePreserving f (shift_measure_preserving a)).trans
      ((shift_measure_preserving a).quasiMeasurePreserving.ae_eq_comp hg)
  · exact hc.comp_homeomorph (Homeomorph.addRight a)
  · exact hs.comp (by fun_prop)

def AreaCore (f : AreaL2) : Prop := LogCore (logChart f)

theorem areaCore_dense : Dense {f | AreaCore f} := by
  change Dense (logChart ⁻¹' {f | LogCore f})
  exact (logChart.toHomeomorph.isOpenQuotientMap.dense_preimage_iff).mpr logCore_dense

theorem areaCore_invariant (a : ℝ) {f : AreaL2} (hf : AreaCore f) :
    AreaCore (areaUnitary a f) := by
  change LogCore (logChart (logChart.symm (logShift a (logChart f))))
  rw [logChart.apply_symm_apply]
  exact logCore_invariant a hf

/-- At the function level the test-domain derivative commutes exactly
with translations. No assumption of closed-operator self-adjointness. -/
theorem derivative_translation (f : ℝ → ℂ) (hf : Differentiable ℝ f) (a t : ℝ) :
    deriv (fun z => f (z+a)) t = deriv f (t+a) := by
  have ht : HasDerivAt (fun z : ℝ => z+a) 1 t := (hasDerivAt_id t).add_const a
  simpa only [Function.comp_def, one_smul] using ((hf (t+a)).hasDerivAt.scomp t ht).deriv

/-- Chain rule realizes the manuscript generator's Euler derivative
in the physical area coordinate x. -/
theorem derivative_euler_coordinate (f : ℝ → ℂ) (hf : Differentiable ℝ f) (x : ℝ) (hx : 0 < x) :
    x • deriv (fun y => f (Real.log y)) x = deriv f (Real.log x) := by
  have h := ((hf (Real.log x)).hasDerivAt.scomp x (Real.hasDerivAt_log hx.ne')).deriv
  change deriv (fun y => f (Real.log y)) x = x⁻¹ • deriv f (Real.log x) at h
  rw [h, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

/-- Weighted endpoint multiplication on the actual smooth log
representatives gives the same grade commutator as the formal
coefficients. In the manuscript use c=−1/2 for a shape coordinate
and c=+1/2 for its conjugate momentum coefficient (θ scales as x⁻¹). -/
theorem derivative_weighted_product (f : ℝ → ℂ) (hf : Differentiable ℝ f) (c t : ℝ) :
    deriv (fun z => Real.exp (c*z) • f z) t -
      Real.exp (c*t) • deriv f t = (c*Real.exp (c*t)) • f t := by
  have hlin : HasDerivAt (fun z : ℝ => c*z) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have he := (hlin.exp.smul (hf t).hasDerivAt).deriv
  change deriv (fun z => Real.exp (c*z) • f z) t = _ at he
  rw [he]
  rw [add_sub_cancel_left, mul_comm (Real.exp _)]

end SAQG.Foundation.AreaHilbert
