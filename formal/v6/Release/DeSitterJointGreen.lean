import Release.DeSitterSharedSlab
import Release.DeSitterMassiveGreen

/-! Actual de Sitter scalar weak Green functions on one prescribed
common slab for every nonnegative mass and spatial momentum, with
joint continuous parameter and time dependence on the slab. -/
namespace SAQG.Release.ConformalScalarKG
open MeasureTheory Set
open scoped Interval Topology
noncomputable section
set_option maxHeartbeats 1300000

theorem deSitter_weak_from_shared_modes (p massSq T : ℝ)
    (hm : 0≤massSq) (hT : 0≤T) (hT₁ : T<1) (u v : ℝ→ℝ)
    (h0 : u 0=0) (h1 : v 0=1)
    (hu : ∀ t∈Icc 0 T, HasDerivAt u (v t) t)
    (hv : ∀ t∈Icc 0 T, HasDerivAt v (-(p^2+(massSq-2)*(deSitterScale t)^2)*u t) t) :
    let G := fun t : ℝ => if 0≤t then u t/deSitterScale t else 0;

      (∀ t<0, G t=0) ∧
      (∀ t∈Icc 0 T, (G t)^2 ≤ Real.exp
        ((1+2*(deSitterScale T)^2+2*deSitterScale T)*t)) ∧
      ∀ φ φ₁ φ₂ : ℝ→ℝ,
        (∀ t∈Icc 0 T, HasDerivAt φ (φ₁ t) t) →
        (∀ t∈Icc 0 T, HasDerivAt φ₁ (φ₂ t) t) →
        ContinuousOn φ₂ (Icc 0 T) → φ T=0 → φ₁ T=0 →
        (∫ t in 0..T, (deSitterScale t)^4*G t *
          mode (deSitterScale t) ((deSitterScale t)^2) p massSq (φ t) (φ₁ t) (φ₂ t))=φ 0 := by
  intro G
  let a := deSitterScale
  have ha : ContinuousOn a (Icc 0 T) := fun t ht =>
    (scale_first (ht.2.trans_lt hT₁)).continuousAt.continuousWithinAt
  let q := fun t => p^2+(massSq-2)*(a t)^2
  have hq : ContinuousOn q (Icc 0 T) := continuousOn_const.add
    (continuousOn_const.mul (ha.pow 2))
  refine ⟨?_,?_,?_⟩
  · intro t ht
    simp [G,not_le_of_gt ht]
  · intro t ht
    simpa only [G,ite_eq_left ht.1] using
      slab_uniform_impulse p massSq T hm hT hT₁ u v h0 h1 hu hv t ht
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
    have H := variablePotential_weak T hT q u v f f₁ f₂ hq h0 h1 hu hv hf hf₁ hc
      (by simp [f,hb]) (by simp [f₁,hb,hb₁])
    have hsource : f 0=φ 0 := by simp [f,a,deSitterScale]
    refine (intervalIntegral.integral_congr_Ioo_of_le hT ?_).trans (H.trans hsource)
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
    change a t^4*(u t/a t)*mode (a t) (a t^2) p massSq (φ t) (φ₁ t) (φ₂ t) = _
    field_simp


theorem deSitter_joint_slab_green (T : ℝ) (hT : 0≤T) (hT₁ : T<1) :
    ∃ G : ((ℝ×ℝ)×ℝ)→ℝ,
      ContinuousOn G ((univ : Set (ℝ×ℝ)) ×ˢ Icc 0 T) ∧
      (∀ p m t, t<0 → G ((p,m),t)=0) ∧
      (∀ p m t, 0≤m → t∈Icc (0:ℝ) T →
        (G ((p,m),t))^2≤Real.exp ((1+2*(deSitterScale T)^2+2*deSitterScale T)*t)) ∧
      ∀ p m, 0≤m → ∀ φ φ₁ φ₂ : ℝ→ℝ,
        (∀ t∈Icc 0 T, HasDerivAt φ (φ₁ t) t) →
        (∀ t∈Icc 0 T, HasDerivAt φ₁ (φ₂ t) t) →
        ContinuousOn φ₂ (Icc 0 T) → φ T=0 → φ₁ T=0 →
        (∫ t in 0..T, (deSitterScale t)^4*G ((p,m),t) *
          mode (deSitterScale t) ((deSitterScale t)^2) p m (φ t) (φ₁ t) (φ₂ t))=φ 0 := by
  obtain ⟨U,hU,h0,hmode⟩ := deSitter_joint_shared_modes T hT hT₁
  let G := fun z : (ℝ×ℝ)×ℝ => if 0≤z.2 then (U z).1 / deSitterScale z.2 else 0
  have ha : ContinuousOn (fun z : (ℝ×ℝ)×ℝ => deSitterScale z.2) (univ ×ˢ Icc 0 T) :=
    fun z hz => ((scale_first (hz.2.2.trans_lt hT₁)).continuousAt.comp
      continuous_snd.continuousAt).continuousWithinAt
  have hcont : ContinuousOn G (univ ×ˢ Icc 0 T) := by
    apply (hU.fst.continuousOn.div ha (fun z hz=> (deSitterScale_pos (hz.2.2.trans_lt hT₁)).ne')).congr
    intro z hz
    simp [G,hz.2.1]
  have hD (p m : ℝ) (hm : 0≤m) :=
    deSitter_weak_from_shared_modes p m T hm hT hT₁
      (fun t => (U ((p,m),t)).1) (fun t => (U ((p,m),t)).2)
      (congrArg Prod.fst (h0 p m)) (congrArg Prod.snd (h0 p m))
      (fun t ht => (hmode p m t ht).1) (fun t ht => (hmode p m t ht).2)
  exact ⟨G,hcont,fun p m t ht => by simp [G,not_le_of_gt ht],
    fun p m t hm ht => (hD p m hm).2.1 t ht,fun p m hm => (hD p m hm).2.2⟩

#print axioms deSitter_joint_slab_green
end
end SAQG.Release.ConformalScalarKG
