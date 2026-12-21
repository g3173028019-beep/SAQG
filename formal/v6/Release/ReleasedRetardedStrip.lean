import Release.ReleasedPoissonDomination
import Release.ReleasedLocalStrip

/-! Uniform local mass of the actual clamped port controls the positive
released measure on the cut even without pointwise principal values. -/
namespace SAQG.Release.ReleasedRetardedStrip
open MeasureTheory Set SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.MeasuredTimelike SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ReleasedPoissonDomination
open SAQG.Release.ReleasedLocalStrip
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 850000

private theorem shifted_inverse_im (s ε y : ℝ) :
    (((y:ℂ)+Boundary.denominator s ε 0)⁻¹).im=Boundary.poisson s ε y := by
  have h : (y:ℂ)+Boundary.denominator s ε 0 = Boundary.denominator s ε y := by
    unfold Boundary.denominator
    push_cast
    ring
  rw [h]
  simp [Boundary.denominator,Boundary.poisson,Complex.inv_im,Complex.normSq_apply,
    Complex.mul_im,Complex.mul_re,pow_two]

private theorem released_poisson_integrable (Q : PositiveShearMeasure) (M F : ℝ)
    (N : Measure ℝ) (h : RetardedPresentation Q M F N) (s ε : ℝ) (he : 0<ε) :
    Integrable (fun t => Boundary.poisson s ε t) N := by
  have hi := (h.2 _ (timelike_retarded_mem s ε he)).1
  exact (Complex.imCLM.integrable_comp hi).congr (ae_of_all _ fun t => shifted_inverse_im s ε t)

private theorem poisson_mass_le_inv_im (Q : PositiveShearMeasure) (M F : ℝ) (hF : 0<F)
    (N : Measure ℝ) (h : RetardedPresentation Q M F N) (s ε : ℝ) (he : 0<ε) :
    (∫ t, Boundary.poisson s ε t ∂N) ≤ ((clampedComplex Q M (Boundary.denominator s ε 0))⁻¹).im := by
  let z := Boundary.denominator s ε 0
  obtain ⟨hi,hR⟩ := h.2 z (timelike_retarded_mem s ε he)
  have hh := Complex.imCLM.integral_comp_comm hi
  change (∫ t : ℝ, (((t:ℂ)+z)⁻¹).im ∂N) = (∫ t : ℝ, ((t:ℂ)+z)⁻¹ ∂N).im at hh
  simp_rw [z,shifted_inverse_im] at hh
  change _ ≤ ((clampedComplex Q M z)⁻¹).im
  rw [hR,Complex.add_im]
  change _ ≤ (((F:ℂ)*z)⁻¹).im+(∫ t, ((t:ℂ)+Boundary.denominator s ε 0)⁻¹ ∂N).im
  rw [← hh,mul_inv_rev,← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add]
  have hZ : (z⁻¹).im=Boundary.poisson s ε 0 := by
    simpa [z] using shifted_inverse_im s ε 0
  rw [hZ]
  exact le_add_of_nonneg_left (by unfold Boundary.poisson; positivity)

theorem released_restrict_ac_of_physical_mass_floor (Q : PositiveShearMeasure) (M F c β ε₀ : ℝ)
    (hM : 0<M) (hF : 0<F) (hc : 0<c) (hβ : 0<β) (hε₀ : 0<ε₀)
    (N : Measure ℝ) [SFinite N] (h : RetardedPresentation Q M F N)
    (U : Set ℝ) (hU : IsOpen U)
    (hFloor : ∀ s∈U, ∀ ε : ℝ, 0<ε → ε<ε₀ → c≤s-ε ∧
      β*((s+ε)-(s-ε))≤Q.mu.real (Ioc (s-ε) (s+ε))) :
    N.restrict U ≪ volume := by
  refine restrict_ac_of_poisson_strip N U hU ((M/(32*Real.pi^2)*(β*c^2))⁻¹) ε₀ hε₀
    (released_poisson_integrable Q M F N h) ?_
  intro s hs ε he he₀
  obtain ⟨h₁,h₂⟩ := hFloor s hs ε he he₀
  exact (poisson_mass_le_inv_im Q M F hF N h s ε he).trans
    (actual_inverse_im_bound_of_local_mass Q M c β s ε hM hc hβ he h₁ h₂)

private theorem physical_real_interval_floor (μ : Measure ℝ) [IsFiniteMeasure μ]
    (w : ℝ → ℝ≥0∞) (hμ : μ=volume.withDensity w)
    (A B l r β : ℝ) (hl : A≤l) (hr : r≤B) (he : l<r) (hb : 0≤β)
    (hwB : ∀ y∈Icc A B, ENNReal.ofReal β≤w y) :
    β*(r-l)≤μ.real (Ioc l r) := by
  have hLo : ENNReal.ofReal (β*(r-l))≤μ (Ioc l r) := by
    rw [hμ,withDensity_apply _ measurableSet_Ioc,ENNReal.ofReal_mul hb,
      ← Real.volume_Ioc,← Measure.restrict_apply_univ]
    rw [← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc l r) measurableSet_Ioc] with y hy
    exact hwB y ⟨hl.trans hy.1.le,hy.2.trans hr⟩
  have H := ENNReal.toReal_mono (measure_ne_top μ _) hLo
  rw [ENNReal.toReal_ofReal (by positivity : 0≤β*(r-l))] at H
  exact H

private theorem restrict_ac_of_countable_cover (N : Measure ℝ) (V : Set ℝ) (U : ℕ → Set ℝ)
    (hCover : V⊆⋃ n,U n) (hU : ∀ n, N.restrict (U n) ≪ volume) :
    N.restrict V ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro S hS hNull
  rw [Measure.restrict_apply hS]
  have H : S∩V⊆⋃ n,S∩U n := by
    intro t ht
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hCover ht.2)
    exact mem_iUnion.mpr ⟨n,⟨ht.1,hn⟩⟩
  apply measure_mono_null H
  rw [measure_iUnion_null_iff]
  intro n
  rw [← Measure.restrict_apply hS]
  exact hU n hNull

/-- Local uniform measured density floors, with no upper or regularity
hypothesis, exclude a singular released spectrum anywhere above the
first genuine edge. The density need not have a global uniform floor. -/
theorem released_ac_above_actual_edge (Q : PositiveShearMeasure) (M F lo : ℝ)
    (hM : 0<M) (hF : 0<F) (hlo : 0<lo)
    (w : ℝ → ℝ≥0∞) (hμ : Q.mu=volume.withDensity w)
    (hFloor : ∀ l r : ℝ, lo<l → l<r →
      ∃ β>0, ∀ y∈Icc l r, ENNReal.ofReal β≤w y)
    (N : Measure ℝ) [SFinite N] (h : RetardedPresentation Q M F N) :
    N.restrict (Ioi lo) ≪ volume := by
  haveI : IsFiniteMeasure Q.mu := Q.finite
  let d (n : ℕ) : ℝ := (n+1:ℝ)⁻¹
  let U (n : ℕ) : Set ℝ := Ioo (lo+d n) (lo+n+1)
  apply restrict_ac_of_countable_cover N (Ioi lo) U
  · intro s hs
    have hx : 0<s-lo := sub_pos.mpr hs
    obtain ⟨n,hn⟩ := exists_nat_gt (max (s-lo) (s-lo)⁻¹)
    have h₁ : s-lo<(n:ℝ) := (le_max_left _ _).trans_lt hn
    have h₂ : (s-lo)⁻¹<(n:ℝ) := (le_max_right _ _).trans_lt hn
    have h₃ : d n<s-lo := by
      unfold d
      have hN : 0<(n:ℝ)+1 := by positivity
      rw [← one_div,div_lt_iff₀ hN]
      have H := mul_lt_mul_of_pos_left h₂ hx
      rw [mul_inv_cancel₀ hx.ne'] at H
      calc
        1 < (s-lo)*n := H
        _ < (s-lo)*(n+1) := mul_lt_mul_of_pos_left (by linarith) hx
    exact mem_iUnion.mpr ⟨n,⟨by linarith,by linarith⟩⟩
  · intro n
    let c := lo+d n/2
    let A := lo+(n:ℝ)+2
    have hd : 0<d n := by unfold d; positivity
    have hd₁ : d n≤1 := by unfold d; exact inv_le_one_of_one_le₀ (by linarith [show (0:ℝ)≤n by positivity])
    have hc : 0<c := by unfold c; positivity
    have hcod : lo<c := by unfold c; linarith
    have hA : c<A := by unfold c A; linarith [show (0:ℝ)≤n by positivity]
    obtain ⟨β,hβ,hB⟩ := hFloor c A hcod hA
    refine released_restrict_ac_of_physical_mass_floor Q M F c β (d n/2) hM hF hc hβ
      (half_pos hd) N h (U n) isOpen_Ioo ?_
    intro s hs ε hε hsm
    have hsL : lo+d n<s := hs.1
    have hsR : s<lo+(n:ℝ)+1 := hs.2
    have hLC : c≤s-ε := by unfold c; linarith
    have hRA : s+ε≤A := by unfold A; linarith
    exact ⟨hLC,physical_real_interval_floor Q.mu w hμ c A _ _ β hLC hRA
      (by linarith) hβ.le hB⟩

#print axioms released_restrict_ac_of_physical_mass_floor
#print axioms released_ac_above_actual_edge
end
end SAQG.Release.ReleasedRetardedStrip
