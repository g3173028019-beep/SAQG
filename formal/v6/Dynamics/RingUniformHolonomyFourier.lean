import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Original §23, lines 6921–6927: the normalized continuous PREPARED
twist law is one real period, not a dynamical ground-state measure.
Fourier averaging and absolutely convergent image exchange below
are for that explicit law. -/
namespace SAQG.Full.Dynamics
open Set MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1250000

def holonomyPeriod : ℝ := 2*Real.pi

theorem holonomyPeriod_pos : 0<holonomyPeriod := by
  unfold holonomyPeriod
  positivity

def holonomyVolume : Measure ℝ := volume.restrict (Ioc 0 holonomyPeriod)

private theorem holonomyVolume_finite : IsFiniteMeasure holonomyVolume := by
  constructor
  unfold holonomyVolume
  rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  exact ENNReal.ofReal_lt_top

def uniformHolonomyAverage (f : ℝ→ℝ) : ℝ :=
  (∫ θ,f θ ∂holonomyVolume)/holonomyPeriod

theorem uniformHolonomyAverage_interval (f : ℝ→ℝ) :
    uniformHolonomyAverage f=(∫ θ in (0:ℝ)..holonomyPeriod,f θ)/holonomyPeriod := by
  rw [intervalIntegral.integral_of_le holonomyPeriod_pos.le]
  rfl

theorem uniformHolonomyAverage_const (c : ℝ) :
    uniformHolonomyAverage (fun _ => c)=c := by
  rw [uniformHolonomyAverage_interval,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_div_cancel_left₀ _ holonomyPeriod_pos.ne']

theorem uniformHolonomyAverage_scale (c : ℝ) (f : ℝ→ℝ) :
    uniformHolonomyAverage (fun θ => c*f θ)=c*uniformHolonomyAverage f := by
  unfold uniformHolonomyAverage
  rw [integral_const_mul,mul_div_assoc]

private theorem uniformHolonomyAverage_add_continuous (f g : ℝ→ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    uniformHolonomyAverage (fun t => f t+g t)=uniformHolonomyAverage f+uniformHolonomyAverage g := by
  simp only [uniformHolonomyAverage_interval]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),add_div]

theorem uniformHolonomyAverage_shiftedCos (w : ℤ) (φ : ℝ) :
    uniformHolonomyAverage (fun θ => Real.cos ((w:ℝ)*θ+φ))=
      if w=0 then Real.cos φ else 0 := by
  by_cases hw : w=0
  · subst w
    simpa using uniformHolonomyAverage_const (Real.cos φ)
  · have hn : (w:ℝ)≠0 := by exact_mod_cast hw
    have hI := intervalIntegral.integral_comp_mul_add
      (a:=0) (b:=holonomyPeriod) Real.cos hn φ
    rw [mul_zero,zero_add,smul_eq_mul,integral_cos] at hI
    have hP : (w:ℝ)*holonomyPeriod+φ=φ+(w:ℝ)*(2*Real.pi) := by
      unfold holonomyPeriod
      ring
    rw [hP,Real.sin_add_int_mul_two_pi,sub_self,mul_zero] at hI
    rw [uniformHolonomyAverage_interval,hI,zero_div,ite_eq_right hw]

theorem uniformHolonomyAverage_cos (w : ℤ) :
    uniformHolonomyAverage (fun θ => Real.cos ((w:ℝ)*θ))=if w=0 then 1 else 0 := by
  simpa only [add_zero,Real.cos_zero] using uniformHolonomyAverage_shiftedCos w 0

theorem uniformHolonomyAverage_cos_first_product (w : ℤ) :
    uniformHolonomyAverage (fun θ => Real.cos ((w:ℝ)*θ)*Real.cos θ)=
      ((if w=1 then (1:ℝ) else 0)+(if w=(-1:ℤ) then 1 else 0))/2 := by
  let f := fun θ => Real.cos (((w-1:ℤ):ℝ)*θ)
  let g := fun θ => Real.cos (((w+1:ℤ):ℝ)*θ)
  have he : (fun θ => Real.cos ((w:ℝ)*θ)*Real.cos θ)=(fun θ => (1/2:ℝ)*(f θ+g θ)) := by
    funext θ
    have h := Real.two_mul_cos_mul_cos ((w:ℝ)*θ) θ
    rw [show (w:ℝ)*θ-θ=(((w-1:ℤ):ℝ)*θ) by push_cast; ring,
        show (w:ℝ)*θ+θ=(((w+1:ℤ):ℝ)*θ) by push_cast; ring] at h
    exact (by dsimp only [f,g]; linarith only [h])
  rw [he,uniformHolonomyAverage_scale,uniformHolonomyAverage_add_continuous f g
      (by unfold f; fun_prop) (by unfold g; fun_prop)]
  unfold f g
  rw [uniformHolonomyAverage_cos,uniformHolonomyAverage_cos]
  have e₁ : w-1=0 ↔ w=1 := by omega
  have e₂ : w+1=0 ↔ w=(-1:ℤ) := by omega
  simp only [e₁,e₂]
  ring

theorem uniformHolonomyAverage_tsum {I : Type} [Countable I] (f : I→ℝ→ℝ) (G : I→ℝ)
    (hf : ∀ i, Measurable (f i)) (hG : Summable G) (hb : ∀ i θ,‖f i θ‖≤G i) :
    uniformHolonomyAverage (fun θ => ∑' i,f i θ)=∑' i,uniformHolonomyAverage (f i) := by
  let hFin := holonomyVolume_finite
  have hV : holonomyVolume.real univ=holonomyPeriod := by
    unfold holonomyVolume Measure.real
    rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal holonomyPeriod_pos.le]
  have hi (i : I) : Integrable (f i) holonomyVolume :=
    Integrable.of_bound (hf i).aestronglyMeasurable (G i) (ae_of_all _ (hb i))
  have hB (i : I) : (∫ θ,‖f i θ‖ ∂holonomyVolume)≤holonomyPeriod*G i := by
    have h := integral_mono_ae (hi i).norm (integrable_const (G i)) (ae_of_all _ (hb i))
    simpa only [integral_const,hV,smul_eq_mul] using h
  have hN : Summable (fun i => ∫ θ,‖f i θ‖ ∂holonomyVolume) :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _)) hB
      (hG.mul_left holonomyPeriod)
  unfold uniformHolonomyAverage
  rw [←integral_tsum_of_summable_integral_norm hi hN]
  simp_rw [div_eq_mul_inv,tsum_mul_right]

#print axioms holonomyPeriod_pos
#print axioms uniformHolonomyAverage_interval
#print axioms uniformHolonomyAverage_const
#print axioms uniformHolonomyAverage_scale
#print axioms uniformHolonomyAverage_shiftedCos
#print axioms uniformHolonomyAverage_cos
#print axioms uniformHolonomyAverage_cos_first_product
#print axioms uniformHolonomyAverage_tsum
end
end SAQG.Full.Dynamics
