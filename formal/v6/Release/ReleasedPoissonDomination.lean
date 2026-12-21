import Release.ReleasedMeasureUnique
import Mathlib.MeasureTheory.Measure.Regular

/-! A uniform positive-width inverse-response strip bound implies local
absolute continuity of the actual released measure. This argument does
not infer a pointwise real PV limit or assume the measure has a density. -/
namespace SAQG.Release.ReleasedPoissonDomination
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

private theorem poisson_nonneg (s ε y : ℝ) (he : 0<ε) : 0≤Boundary.poisson s ε y := by
  unfold Boundary.poisson
  positivity

private theorem poisson_flip (s ε y : ℝ) :
    Boundary.poisson s ε y = Boundary.poisson y ε s := by
  unfold Boundary.poisson
  congr 1
  ring

private theorem poisson_real_integrable (s ε : ℝ) (he : 0<ε) :
    Integrable (fun y => Boundary.poisson s ε y) := by
  apply Integrable.of_integral_ne_zero
  have h := Boundary.poisson_scale (fun _=>1) s ε he
  simp only [one_mul] at h
  rw [h]
  have hI := integral_cauchyPDFReal_eq_one 0 (γ:=1) (by norm_num)
  simp only [cauchyPDFReal, NNReal.coe_one, mul_one, sub_zero, one_pow, integral_const_mul] at hI
  have hRef := (inv_mul_eq_iff_eq_mul₀ Real.pi_ne_zero).mp hI
  rw [mul_one] at hRef
  simpa only [add_comm (1:ℝ),hRef] using Real.pi_ne_zero

private theorem poisson_open_mass_limit (U : Set ℝ) (hU : IsOpen U) (t : ℝ) (ht : t∈U) :
    Tendsto (fun e : ℝ => ∫⁻ s in U, ENNReal.ofReal (Boundary.poisson s e t))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal Real.pi)) := by
  let f := U.indicator (fun _ : ℝ => (1:ℝ))
  have hB (s : ℝ) : |f s|≤1 := by
    by_cases hs : s∈U <;> simp [f,hs]
  have hC : ContinuousAt f t := by
    have hc : ContinuousAt (fun _ : ℝ => (1:ℝ)) t := continuousAt_const
    apply hc.congr
    filter_upwards [hU.mem_nhds ht] with x hx
    simp [f,hx]
  have H := Boundary.poisson_tendsto f t 1 hB
    (measurable_const.indicator hU.measurableSet) hC
  have hF : f t=1 := indicator_of_mem ht _
  rw [hF,mul_one] at H
  have H' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he
  have he' : 0<e := he
  have hv : (fun s : ℝ => f s*Boundary.poisson t e s) =
       U.indicator (fun s => Boundary.poisson s e t) := by
    funext s
    by_cases hs : s∈U <;> simp [f,hs,poisson_flip t e s]
  change ENNReal.ofReal (∫ s : ℝ, f s*Boundary.poisson t e s) = _
  rw [hv,integral_indicator hU.measurableSet]
  exact ofReal_integral_eq_lintegral_ofReal
    ((poisson_real_integrable t e he').congr (ae_of_all _ fun s => poisson_flip t e s)).integrableOn
    (ae_of_all _ fun s => poisson_nonneg s e t he')

/-- A real uniform strip bound on the smoothed density of N gives
a measure bound for all open sets in the tested strip. -/
theorem open_mass_le_volume_of_poisson_bound (N : Measure ℝ) [SFinite N]
    (U O : Set ℝ) (hO : IsOpen O) (hOU : O⊆U) (C ε₀ : ℝ)
    (hε₀ : 0<ε₀)
    (hI : ∀ s ε : ℝ, 0<ε → Integrable (fun y => Boundary.poisson s ε y) N)
    (hB : ∀ s∈U, ∀ ε : ℝ, 0<ε → ε<ε₀ → (∫ y, Boundary.poisson s ε y ∂N)≤C) :
    ENNReal.ofReal Real.pi * N O ≤ ENNReal.ofReal C * volume O := by
  let A (e t : ℝ) := ∫⁻ s in O, ENNReal.ofReal (Boundary.poisson s e t)
  have hMa (e : ℝ) : Measurable (fun p : ℝ×ℝ => ENNReal.ofReal (Boundary.poisson p.2 e p.1)) := by
    unfold Boundary.poisson
    fun_prop
  have hM (e : ℝ) : Measurable (A e) := (hMa e).lintegral_prod_right'
  have hLower : ENNReal.ofReal Real.pi * N O ≤ ∫⁻ t, liminf (fun e => A e t) (𝓝[>] 0) ∂N := by
    calc
      _ = ∫⁻ t, O.indicator (fun _ => ENNReal.ofReal Real.pi) t ∂N := by
        rw [lintegral_indicator hO.measurableSet,lintegral_const,Measure.restrict_apply_univ]
      _ ≤ _ := by
        apply lintegral_mono
        intro t
        by_cases ht : t∈O
        · rw [indicator_of_mem ht]
          exact (poisson_open_mass_limit O hO t ht).liminf_eq.ge
        · simp [ht]
  have hF := lintegral_liminf_le (μ:=N) (u:=𝓝[>] (0:ℝ)) hM
  refine hLower.trans (hF.trans ?_)
  have hEvt : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e ∈ Ioo (0:ℝ) ε₀ := Ioo_mem_nhdsGT hε₀
  refine liminf_le_of_frequently_le' ((hEvt.mono ?_).frequently)
  intro e he
  calc
    (∫⁻ t, A e t ∂N) =
        ∫⁻ s in O, ∫⁻ t, ENNReal.ofReal (Boundary.poisson s e t) ∂N :=
      lintegral_lintegral_swap (hMa e).aemeasurable
    _ ≤ ∫⁻ _ in O, ENNReal.ofReal C := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) hO.measurableSet] with s hs
      rw [← ofReal_integral_eq_lintegral_ofReal (hI s e he.1)
        (ae_of_all _ (fun y => poisson_nonneg s e y he.1))]
      exact ENNReal.ofReal_le_ofReal (hB s (hOU hs) e he.1 he.2)
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]

theorem restrict_ac_of_poisson_strip (N : Measure ℝ) [SFinite N]
    (U : Set ℝ) (hU : IsOpen U) (C ε₀ : ℝ) (hε₀ : 0<ε₀)
    (hI : ∀ s ε : ℝ, 0<ε → Integrable (fun y => Boundary.poisson s ε y) N)
    (hB : ∀ s∈U, ∀ ε : ℝ, 0<ε → ε<ε₀ → (∫ y, Boundary.poisson s ε y ∂N)≤C) :
    N.restrict U ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro S hS hNull
  rw [Measure.restrict_apply hS]
  let T := S∩U
  have hT : volume T=0 := measure_mono_null inter_subset_left hNull
  have hp (r : ℝ) (hr : 0<r) :
      ENNReal.ofReal Real.pi*N T ≤ ENNReal.ofReal C*ENNReal.ofReal r := by
    obtain ⟨W,hTW,hW,hWvol⟩ := T.exists_isOpen_lt_of_lt (μ:=volume) (ENNReal.ofReal r)
      (by rw [hT]; exact ENNReal.ofReal_pos.2 hr)
    let O := W∩U
    have hTO : T⊆O := fun t ht => ⟨hTW ht,ht.2⟩
    calc
      _ ≤ ENNReal.ofReal Real.pi*N O := by
        have H := measure_mono (μ:=N) hTO
        gcongr
      _ ≤ ENNReal.ofReal C*volume O :=
        open_mass_le_volume_of_poisson_bound N U O (hW.inter hU) inter_subset_right C ε₀ hε₀ hI hB
      _ ≤ _ := by
        have H : volume O≤ENNReal.ofReal r := (measure_mono inter_subset_left).trans hWvol.le
        gcongr
  have hLim : Tendsto (fun r : ℝ => ENNReal.ofReal C*ENNReal.ofReal r) (𝓝[>] 0) (𝓝 0) := by
    have hC : Continuous (fun r : ℝ => ENNReal.ofReal C*ENNReal.ofReal r) :=
      (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp ENNReal.continuous_ofReal
    have hT₀ := hC.continuousAt (x:=0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    simpa using hT₀
  have hb : ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal Real.pi*N T ≤ ENNReal.ofReal C*ENNReal.ofReal r := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
    exact hp r hr
  have hZ := nonpos_iff_eq_zero.mp (ge_of_tendsto hLim hb)
  exact (mul_eq_zero.mp hZ).resolve_left (ENNReal.ofReal_pos.2 Real.pi_pos).ne'

#print axioms open_mass_le_volume_of_poisson_bound
#print axioms restrict_ac_of_poisson_strip
end
end SAQG.Release.ReleasedPoissonDomination
