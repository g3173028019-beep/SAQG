import Release.DeSitterScalarLocal
import Release.DeSitterScalarEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A genuinely constructed retarded weak Green function for every
fixed massive spatial Fourier fibre of the non-flat de Sitter patch,
on a positive local slab. This is not an arbitrary curved Cauchy
problem or a single common slab uniform over existence for all masses. -/
namespace SAQG.Release.ConformalScalarKG
open MeasureTheory Set
open scoped Interval Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem variablePotential_weak (T : ℝ) (hT : 0≤T) (q u v φ φ₁ φ₂ : ℝ→ℝ)
    (hq : ContinuousOn q (Icc 0 T))
    (h0 : u 0=0) (h1 : v 0=1)
    (hu : ∀ t∈Icc 0 T, HasDerivAt u (v t) t)
    (hv : ∀ t∈Icc 0 T, HasDerivAt v (-q t*u t) t)
    (hφ : ∀ t∈Icc 0 T, HasDerivAt φ (φ₁ t) t)
    (hφ₁ : ∀ t∈Icc 0 T, HasDerivAt φ₁ (φ₂ t) t)
    (hφ₂ : ContinuousOn φ₂ (Icc 0 T)) (hb : φ T=0) (hb₁ : φ₁ T=0) :
    (∫ t in 0..T, u t*(φ₂ t+q t*φ t))=φ 0 := by
  let W := fun t => u t*φ₁ t-v t*φ t
  have hW (t : ℝ) (ht : t∈Icc 0 T) :
      HasDerivAt W (u t*(φ₂ t+q t*φ t)) t := by
    have H := ((hu t ht).mul (hφ₁ t ht)).sub ((hv t ht).mul (hφ t ht))
    change HasDerivAt W _ t at H
    convert H using 1
    ring
  have cu : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have cφ : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have ci : ContinuousOn (fun t => u t*(φ₂ t+q t*φ t)) (Icc 0 T) :=
    cu.mul (hφ₂.add (hq.mul cφ))
  have ii : IntervalIntegrable (fun t => u t*(φ₂ t+q t*φ t)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hT]
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := W) (fun t ht => hW t (by simpa only [uIcc_of_le hT] using ht)) ii
  simpa [W,hb,hb₁,h0,h1] using H

theorem deSitter_all_mass_local_green (p massSq : ℝ) (hm : 0≤massSq) :
    ∃ T : ℝ, 0<T ∧ T<1 ∧ ∃ G : ℝ→ℝ,
      (∀ t<0, G t=0) ∧
      (∀ t∈Icc 0 T, (G t)^2 ≤ Real.exp
        ((1+2*(deSitterScale T)^2+2*deSitterScale T)*t)) ∧
      ∀ φ φ₁ φ₂ : ℝ→ℝ,
        (∀ t∈Icc 0 T, HasDerivAt φ (φ₁ t) t) →
        (∀ t∈Icc 0 T, HasDerivAt φ₁ (φ₂ t) t) →
        ContinuousOn φ₂ (Icc 0 T) → φ T=0 → φ₁ T=0 →
        (∫ t in 0..T, (deSitterScale t)^4*G t *
          mode (deSitterScale t) ((deSitterScale t)^2) p massSq (φ t) (φ₁ t) (φ₂ t))=φ 0 := by
  obtain ⟨T,hT,hT₁,u,v,h0,h1,hu,hv⟩ := deSitter_local_massive_solution p massSq
  let a := deSitterScale
  let G := fun t => if 0≤t then u t/a t else 0
  have ha : ContinuousOn a (Icc 0 T) := fun t ht =>
    (scale_first (ht.2.trans_lt hT₁)).continuousAt.continuousWithinAt
  let q := fun t => p^2+(massSq-2)*(a t)^2
  have hq : ContinuousOn q (Icc 0 T) := continuousOn_const.add
    (continuousOn_const.mul (ha.pow 2))
  refine ⟨T,hT,hT₁,G,?_,?_,?_⟩
  · intro t ht
    simp [G,not_le_of_gt ht]
  · intro t ht
    simpa only [G,ite_eq_left ht.1] using
      slab_uniform_impulse p massSq T hm hT.le hT₁ u v h0 h1 hu hv t ht
  · intro φ φ₁ φ₂ hφ hφ₁ hφ₂ hb hb₁
    let f := fun t => a t*φ t
    let f₁ := fun t => (a t)^2*φ t+a t*φ₁ t
    let f₂ := fun t => 2*(a t)^3*φ t+2*(a t)^2*φ₁ t+a t*φ₂ t
    have hf (t : ℝ) (ht : t∈Icc 0 T) : HasDerivAt f (f₁ t) t :=
      rescaled_first a (fun u=> (a u)^2) φ φ₁ (scale_first (ht.2.trans_lt hT₁)) (hφ t ht)
    have hf₁ (t : ℝ) (ht : t∈Icc 0 T) : HasDerivAt f₁ (f₂ t) t :=
      rescaled_second a (fun u=> (a u)^2) (fun u=> 2*(a u)^3) φ φ₁ φ₂
        (scale_first (ht.2.trans_lt hT₁)) (scale_second (ht.2.trans_lt hT₁)) (hφ t ht) (hφ₁ t ht)
    have cφ : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
    have cφ₁ : ContinuousOn φ₁ (Icc 0 T) := fun t ht => (hφ₁ t ht).continuousAt.continuousWithinAt
    have hc : ContinuousOn f₂ (Icc 0 T) :=
      (((continuousOn_const.mul (ha.pow 3)).mul cφ).add
        ((continuousOn_const.mul (ha.pow 2)).mul cφ₁)).add (ha.mul hφ₂)
    have H := variablePotential_weak T hT.le q u v f f₁ f₂ hq h0 h1 hu hv hf hf₁ hc
      (by simp [f,hb]) (by simp [f₁,hb,hb₁])
    have hsource : f 0=φ 0 := by simp [f,a,deSitterScale]
    refine (intervalIntegral.integral_congr_Ioo_of_le hT.le ?_).trans (H.trans hsource)
    intro t ht
    have hne : a t ≠ 0 := (deSitterScale_pos (ht.2.trans hT₁)).ne'
    change a t^4*G t*mode (a t) (a t^2) p massSq (φ t) (φ₁ t) (φ₂ t) =
      u t*(f₂ t+q t*f t)
    have hq₀ : p^2+massSq*a t^2-2*a t^3/a t=q t := by
      dsimp [q]
      field_simp
      ring
    have hac := conformal_mode_values (a t) (a t^2) (2*a t^3)
      p massSq (φ t) (φ₁ t) (φ₂ t) hne
    rw [hq₀] at hac
    change a t^3*mode (a t) (a t^2) p massSq (φ t) (φ₁ t) (φ₂ t) =
      f₂ t+q t*f t at hac
    rw [← hac]
    simp only [G,ite_eq_left ht.1.le]
    field_simp

#print axioms deSitter_all_mass_local_green
end
end SAQG.Release.ConformalScalarKG
