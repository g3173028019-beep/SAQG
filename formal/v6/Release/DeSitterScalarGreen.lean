import Release.ConformalScalarKG
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact scalar retarded Green normalization in a genuine curved
Poincaré patch (de Sitter scale a=(1-t)⁻¹, H=1, m²=2). The volume-based
source is the unit impulse for each spatial Fourier mode. The proof
only uses smooth test data on the time slab, not an extension through
the chart boundary. This is a single fibre mass, not all mass squares. -/
namespace SAQG.Release.ConformalScalarKG
open MeasureTheory Set SAQG.Release.ScalarRetardedOscillator
open scoped Interval Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem sine_local_weak (ω T : ℝ) (hT : 0≤T)
    (φ φ₁ φ₂ : ℝ→ℝ)
    (h₁ : ∀ t∈Icc 0 T, HasDerivAt φ (φ₁ t) t)
    (h₂ : ∀ t∈Icc 0 T, HasDerivAt φ₁ (φ₂ t) t)
    (hc₂ : ContinuousOn φ₂ (Icc 0 T)) (hv : φ T=0) (hv₁ : φ₁ T=0) :
    (∫ t in 0..T, sine ω t*(φ₂ t+ω^2*φ t)) = φ 0 := by
  let u := sine ω
  let u₁ := fun t => Real.cos (ω*t)
  let u₂ := fun t => -(ω^2)*u t
  have Hu₁ : ∀ t, HasDerivAt u (u₁ t) t := sine_differentiates ω
  have Hu₂ : ∀ t, HasDerivAt u₁ (u₂ t) t := by
    have he : u₁ = deriv u := funext fun t => (Hu₁ t).deriv.symm
    rw [he]
    exact sine_second_order ω
  have cu : Continuous u := continuous_iff_continuousAt.mpr (fun t => (Hu₁ t).continuousAt)
  have cu₁ : Continuous u₁ := continuous_iff_continuousAt.mpr (fun t => (Hu₂ t).continuousAt)
  have cu₂ : Continuous u₂ := continuous_const.mul cu
  have cφ : ContinuousOn φ [[(0:ℝ),T]] := by
    rw [uIcc_of_le hT]
    exact fun t ht => (h₁ t ht).continuousAt.continuousWithinAt
  have cφ₁ : ContinuousOn φ₁ [[(0:ℝ),T]] := by
    rw [uIcc_of_le hT]
    exact fun t ht => (h₂ t ht).continuousAt.continuousWithinAt
  have cφ₂ : ContinuousOn φ₂ [[(0:ℝ),T]] := by rwa [uIcc_of_le hT]
  have hinside {t : ℝ} (ht : t∈Ioo (min 0 T) (max 0 T)) : t∈Icc 0 T := by
    rw [min_eq_left hT,max_eq_right hT] at ht
    exact ⟨ht.1.le,ht.2.le⟩
  have hA : (∫ t in 0..T, u₁ t*φ₁ t + u t*φ₂ t)=0 := by
    simpa [hv₁,u,sine] using
      intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
        cu.continuousOn cφ₁ (fun t _ => Hu₁ t) (fun t ht => h₂ t (hinside ht))
        (cu₁.intervalIntegrable 0 T) cφ₂.intervalIntegrable
  have hB : (∫ t in 0..T, u₂ t*φ t + u₁ t*φ₁ t)=-(φ 0) := by
    simpa [hv,u₁] using
      intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
        cu₁.continuousOn cφ (fun t _ => Hu₂ t) (fun t ht => h₁ t (hinside ht))
        (cu₂.intervalIntegrable 0 T) cφ₁.intervalIntegrable
  calc
    _ = ∫ t in 0..T, (u₁ t*φ₁ t+u t*φ₂ t)-(u₂ t*φ t+u₁ t*φ₁ t) := by
      congr 1
      funext t
      change u t*(φ₂ t+ω^2*φ t)=_
      dsimp [u₂]
      ring
    _ = φ 0 := by
      have A : IntervalIntegrable (fun t => u₁ t*φ₁ t+u t*φ₂ t) volume 0 T :=
        ((cu₁.continuousOn.mul cφ₁).add (cu.continuousOn.mul cφ₂)).intervalIntegrable
      have B : IntervalIntegrable (fun t => u₂ t*φ t+u₁ t*φ₁ t) volume 0 T :=
        ((cu₂.continuousOn.mul cφ).add (cu₁.continuousOn.mul cφ₁)).intervalIntegrable
      rw [intervalIntegral.integral_sub A B,hA,hB,zero_sub,neg_neg]

def curvedRetarded (p t : ℝ) : ℝ := retarded p 0 t / deSitterScale t

theorem curvedRetarded_past (p t : ℝ) (ht : t≤0) : curvedRetarded p t=0 := by
  rw [curvedRetarded,(retarded_oscillator p 0 le_rfl).1 t ht,zero_div]

theorem deSitter_weak_green (p T : ℝ) (hT : 0≤T) (hT₁ : T<1)
    (φ φ₁ φ₂ : ℝ→ℝ)
    (h₁ : ∀ t∈Icc 0 T, HasDerivAt φ (φ₁ t) t)
    (h₂ : ∀ t∈Icc 0 T, HasDerivAt φ₁ (φ₂ t) t)
    (hc₂ : ContinuousOn φ₂ (Icc 0 T)) (hv : φ T=0) (hv₁ : φ₁ T=0) :
    (∫ t in 0..T, (deSitterScale t)^4*curvedRetarded p t *
      mode (deSitterScale t) ((deSitterScale t)^2) p 2 (φ t) (φ₁ t) (φ₂ t)) = φ 0 := by
  let a := deSitterScale
  let f := fun t => a t*φ t
  let f₁ := fun t => (a t)^2*φ t+a t*φ₁ t
  let f₂ := fun t => 2*(a t)^3*φ t+2*(a t)^2*φ₁ t+a t*φ₂ t
  have hd₁ (t : ℝ) (ht : t∈Icc 0 T) : HasDerivAt f (f₁ t) t :=
    rescaled_first a (fun u=> (a u)^2) φ φ₁ (scale_first (ht.2.trans_lt hT₁)) (h₁ t ht)
  have hd₂ (t : ℝ) (ht : t∈Icc 0 T) : HasDerivAt f₁ (f₂ t) t :=
    rescaled_second a (fun u=> (a u)^2) (fun u=> 2*(a u)^3) φ φ₁ φ₂
      (scale_first (ht.2.trans_lt hT₁)) (scale_second (ht.2.trans_lt hT₁)) (h₁ t ht) (h₂ t ht)
  have ha : ContinuousOn a (Icc 0 T) := fun t ht =>
    (scale_first (ht.2.trans_lt hT₁)).continuousAt.continuousWithinAt
  have cφ : ContinuousOn φ (Icc 0 T) := fun t ht => (h₁ t ht).continuousAt.continuousWithinAt
  have cφ₁ : ContinuousOn φ₁ (Icc 0 T) := fun t ht => (h₂ t ht).continuousAt.continuousWithinAt
  have hc : ContinuousOn f₂ (Icc 0 T) := by
    exact (((continuousOn_const.mul (ha.pow 3)).mul cφ).add
      ((continuousOn_const.mul (ha.pow 2)).mul cφ₁)).add (ha.mul hc₂)
  have H := sine_local_weak (Real.sqrt (p^2)) T hT f f₁ f₂ hd₁ hd₂ hc
    (by simp [f,hv]) (by simp [f₁,hv,hv₁])
  rw [Real.sq_sqrt (sq_nonneg p)] at H
  have h0 : f 0=φ 0 := by simp [f,a,deSitterScale]
  refine (intervalIntegral.integral_congr_Ioo_of_le hT ?_).trans (H.trans h0)
  intro t ht
  have ht₁ : t<1 := ht.2.trans hT₁
  have hne : a t≠0 := (deSitterScale_pos ht₁).ne'
  have hp : curvedRetarded p t = sine (Real.sqrt (p^2)) t / a t := by
    simp [curvedRetarded,retarded,max_eq_left ht.1.le,a]
  change a t^4*curvedRetarded p t *
      mode (a t) (a t^2) p 2 (φ t) (φ₁ t) (φ₂ t) =
    sine (Real.sqrt (p^2)) t*(f₂ t+p^2*f t)
  rw [hp]
  have hm : a t^3 * mode (a t) (a t^2) p 2 (φ t) (φ₁ t) (φ₂ t) =
      f₂ t+p^2*f t := deSitter_tuned p t (φ t) (φ₁ t) (φ₂ t) ht₁
  rw [← hm]
  field_simp

#print axioms curvedRetarded_past
#print axioms deSitter_weak_green
end
end SAQG.Release.ConformalScalarKG
