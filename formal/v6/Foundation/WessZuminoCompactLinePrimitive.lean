import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Compact Euclidean top-density primitive, one coordinate at a time.
Subtracting the actual one-coordinate integral multiplied by a
normalized bump leaves a zero-mass slice with a compact primitive.
This is the analytic step used in the later three-coordinate
construction; no sphere period is asserted here. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory Filter
open scoped Interval Topology ContDiff
namespace SAQG.Foundation.WessZumino
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def wzLineMass (f : E × ℝ → ℝ) (a b : ℝ) (p : E) : ℝ :=
  ∫ t in a..b, f (p,t)

noncomputable def wzLinePrimitive (f : E × ℝ → ℝ) (a : ℝ) (x : E × ℝ) : ℝ :=
  wzLineMass f a x.2 x.1

theorem wzLineMass_contDiff (f : E × ℝ → ℝ) {n : ℕ∞} (hf : ContDiff ℝ n f)
    (a b : ℝ) (hab : a ≤ b) : ContDiff ℝ n (wzLineMass f a b) := by
  have h := ContDiff.parametric_integral
    (f := fun (p : E) (t : ℝ) => f (p,t)) (μ := (volume : Measure ℝ))
    (k := Icc a b) (s₀ := Icc a b) isCompact_Icc Subset.rfl measure_Icc_lt_top.ne hf
  change ContDiff ℝ n (fun p : E => ∫ t in a..b, f (p,t))
  simpa only [intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc] using h

theorem wzLinePrimitive_contDiff (f : E × ℝ → ℝ) {n : ℕ∞} (hf : ContDiff ℝ n f)
    (a : ℝ) : ContDiff ℝ n (wzLinePrimitive f a) := by
  let g (q : E × ℝ) (t : ℝ) := (q.2-a)*f (q.1,a+(q.2-a)*t)
  have hg : ContDiff ℝ n (Function.uncurry g) := by
    have hx : ContDiff ℝ n (fun r : (E × ℝ) × ℝ => r.1.2-a) :=
      (contDiff_snd.comp contDiff_fst).sub contDiff_const
    have hs : ContDiff ℝ n (fun r : (E × ℝ) × ℝ => a+(r.1.2-a)*r.2) :=
      contDiff_const.add (hx.mul contDiff_snd)
    exact hx.mul (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk hs))
  have h := hg.parametric_integral (μ := (volume : Measure ℝ)) (k := Icc (0:ℝ) 1)
    (s₀ := Icc (0:ℝ) 1) isCompact_Icc Subset.rfl measure_Icc_lt_top.ne
  convert h using 1
  funext q
  calc
    wzLinePrimitive f a q = (q.2-a) * ∫ t in (0:ℝ)..1, f (q.1,a+(q.2-a)*t) := by
      have hcv := intervalIntegral.smul_integral_comp_add_mul (f := fun t => f (q.1,t))
        (a := (0:ℝ)) (b := 1) (q.2-a) a
      have he : a+(q.2-a) = q.2 := by ring
      simpa only [wzLinePrimitive,wzLineMass,smul_eq_mul,mul_zero,add_zero,mul_one,he] using hcv.symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
        ← integral_const_mul]

theorem wzLinePrimitive_partial (f : E × ℝ → ℝ) (hf : Continuous f) (a : ℝ) (p : E) (t : ℝ) :
    HasDerivAt (fun u => wzLinePrimitive f a (p,u)) (f (p,t)) t :=
  (hf.comp (continuous_const.prodMk continuous_id)).integral_hasStrictDerivAt a t |>.hasDerivAt

theorem wzLinePrimitive_compact (f : E × ℝ → ℝ) (hf : Continuous f)
    (K : Set E) (hK : IsCompact K) (a b : ℝ) (hab : a ≤ b)
    (hzero : ∀ q ∉ K ×ˢ Ioo a b, f q = 0) (hMass : ∀ p, wzLineMass f a b p = 0) :
    HasCompactSupport (wzLinePrimitive f a) := by
  apply HasCompactSupport.intro (hK.prod (isCompact_Icc (a := a) (b := b)))
  intro q hq
  let F (t : ℝ) := f (q.1,t)
  have hF : Continuous F := hf.comp (continuous_const.prodMk continuous_id)
  change (∫ t in a..q.2,F t) = 0
  by_cases hp : q.1 ∈ K
  · have ht : q.2 ∉ Icc a b := fun h => hq ⟨hp,h⟩
    simp only [mem_Icc,not_and_or,not_le] at ht
    rcases ht with ht | ht
    · have hL : (∫ t in q.2..a,F t) = 0 := by
        rw [← intervalIntegral.integral_zero]
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht.le]
        intro t ht'
        exact hzero (q.1,t) (fun h => (not_lt_of_ge ht'.2) h.2.1)
      rw [intervalIntegral.integral_symm q.2 a,hL,neg_zero]
    · have hR : (∫ t in b..q.2,F t) = 0 := by
        rw [← intervalIntegral.integral_zero]
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht.le]
        intro t ht'
        exact hzero (q.1,t) (fun h => (not_lt_of_ge ht'.1) h.2.2)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable a b)
        (hF.intervalIntegrable b q.2),hR,add_zero]
      exact hMass q.1
  · rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t _
    exact hzero (q.1,t) (fun h => hp h.1)

theorem wzLineMass_zero_outside (f : E × ℝ → ℝ) (K : Set E) (a b : ℝ)
    (hzero : ∀ q ∉ K ×ˢ Ioo a b, f q = 0) (p : E) (hp : p ∉ K) :
    wzLineMass f a b p = 0 := by
  unfold wzLineMass
  rw [← intervalIntegral.integral_zero]
  exact intervalIntegral.integral_congr (fun t _ => hzero (p,t) (fun h => hp h.1))

noncomputable def wzLineCorrected (f : E × ℝ → ℝ) (φ : ℝ → ℝ) (a b : ℝ) (q : E × ℝ) : ℝ :=
  f q - wzLineMass f a b q.1 * φ q.2

/-- Fortify one slicing step: the exact primitive is smooth and compact,
with transverse remainder the actual integrated slice times the bump. -/
theorem wzLineCorrected_compact_primitive (f : E × ℝ → ℝ) (φ : ℝ → ℝ)
    {n : ℕ∞} (hf : ContDiff ℝ n f) (hφ : ContDiff ℝ n φ)
    (K : Set E) (hK : IsCompact K) (a b : ℝ) (hab : a ≤ b)
    (hzero : ∀ q ∉ K ×ˢ Ioo a b, f q = 0) (hφzero : ∀ t ∉ Ioo a b, φ t = 0)
    (hφint : (∫ t in a..b, φ t) = 1) :
    ∃ V : E × ℝ → ℝ, ContDiff ℝ n V ∧ HasCompactSupport V ∧
      ∀ p t, HasDerivAt (fun u => V (p,u)) (f (p,t) - wzLineMass f a b p * φ t) t := by
  let g := wzLineCorrected f φ a b
  have hg : ContDiff ℝ n g := hf.sub (((wzLineMass_contDiff f hf a b hab).comp contDiff_fst).mul
    (hφ.comp contDiff_snd))
  have hgzero (q : E × ℝ) (hq : q ∉ K ×ˢ Ioo a b) : g q = 0 := by
    change f q - wzLineMass f a b q.1 * φ q.2 = 0
    rw [hzero q hq]
    by_cases hq' : q.1 ∈ K
    · rw [hφzero q.2 (fun h' => hq ⟨hq',h'⟩),mul_zero,sub_zero]
    · rw [wzLineMass_zero_outside f K a b hzero q.1 hq',zero_mul,sub_zero]
  have hgz (p : E) : wzLineMass g a b p = 0 := by
    change (∫ t in a..b, f (p,t)-wzLineMass f a b p*φ t) = 0
    have hF : Continuous (fun t => f (p,t)) := hf.continuous.comp (continuous_const.prodMk continuous_id)
    have hG : Continuous (fun t => wzLineMass f a b p * φ t) := continuous_const.mul hφ.continuous
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,hφint,mul_one]
    exact sub_self _
  exact ⟨wzLinePrimitive g a,wzLinePrimitive_contDiff g hg a,
    wzLinePrimitive_compact g hg.continuous K hK a b hab hgzero hgz,
    fun p t => wzLinePrimitive_partial g hg.continuous a p t⟩

end
end SAQG.Foundation.WessZumino
