import Release.LogDispersion
import Mathlib.Analysis.Complex.MeanValue

/-! Imaginary-boundary uniqueness for a bounded harmonic component.
Only genuine lower-side limits of the imaginary part are required, not
joint continuity of the real Cauchy principal value. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 350
open Complex MeasureTheory Set Filter Metric
open scoped Topology
namespace SAQG.Release.Section33
open SAQG.Release.LogDispersion

private def lowerCayley (z w : ℂ) : ℂ :=
  (z.re:ℂ) + ((z.im:ℂ)*I) * ((1+w)/(1-w))

private theorem cayley_imaginary (z w : ℂ) :
    (lowerCayley z w).im = z.im * ((1-‖w‖^2)/normSq (1-w)) := by
  unfold lowerCayley
  simp only [add_im,ofReal_im,zero_add,mul_im,mul_re,ofReal_re,I_re,I_im,mul_zero,
    zero_mul,sub_zero,mul_one,add_zero,div_re,one_re,one_im,add_re,sub_re,sub_im,
    zero_sub]
  rw [←add_div,←normSq_eq_norm_sq w]
  simp only [normSq_apply]
  ring

private theorem cayley_zero (z : ℂ) : lowerCayley z 0=z := by
  simp [lowerCayley]

private theorem cayley_maps_lower (z : ℂ) (hz : z.im<0) :
    MapsTo (lowerCayley z) (ball 0 1) Lower := by
  intro w hw
  have H : ‖w‖<1 := by simpa only [mem_ball,dist_zero_right] using hw
  have D : (1:ℂ)-w≠0 := by
    intro h
    have he : w=1 := (sub_eq_zero.mp h).symm
    simp [he] at H
  change (lowerCayley z w).im<0
  rw [cayley_imaginary]
  exact mul_neg_of_neg_of_pos hz (div_pos (by nlinarith [norm_nonneg w]) (normSq_pos.mpr D))

private theorem ray_exceptions_countable : {θ : ℝ | circleMap 0 1 θ=1}.Countable := by
  refine (countable_range (fun n : ℤ=> (n:ℝ)*(2*Real.pi))).mono ?_
  intro θ hθ
  have E : Complex.exp ((θ:ℂ)*I)=1 := by simpa [circleMap_zero] using hθ
  obtain ⟨n,H⟩ := Complex.exp_eq_one_iff.mp E
  refine ⟨n,?_⟩
  have h := congrArg Complex.im H
  simpa [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.intCast_re,Complex.intCast_im] using h.symm

theorem imaginary_lower_unique_boundary_only (F : ℂ→ℂ) (B : ℝ)
    (hD : DifferentiableOn ℂ F Lower) (hB : ∀ z ∈ Lower, |(F z).im|≤B)
    (hTr : ∀ x : ℝ, Tendsto (fun w=>(F w).im) (𝓝[Lower] (x:ℂ)) (𝓝 0))
    (z : ℂ) (hz : z∈Lower) : (F z).im=0 := by
  let A := F ∘ lowerCayley z
  have maps := cayley_maps_lower z hz
  have D : DifferentiableOn ℂ A (ball 0 1) := by
    apply hD.comp _ maps
    intro w hw
    have w1 : w≠1 := by
      intro H
      simp [H] at hw
    unfold lowerCayley
    exact (show DifferentiableAt ℂ (fun t : ℂ=>(z.re:ℂ)+((z.im:ℂ)*I)*((1+t)/(1-t))) w from by
      fun_prop (disch := exact sub_ne_zero.mpr (Ne.symm w1))).differentiableWithinAt
  let d := Ioc (0:ℝ) (2*Real.pi)
  let l := 𝓝[Ioo (0:ℝ) 1] (1:ℝ)
  have : NeBot l := by
    unfold l
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]
    simp
  let φ := fun (r θ : ℝ)=>(A (circleMap 0 r θ)).im
  have C (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) : Real.circleAverage (fun w=>(A w).im) 0 r = (F z).im := by
    have hR : closure (ball (0:ℂ) r)⊆ball 0 1 := by rw [closure_ball _ hr.1.ne']; exact closedBall_subset_ball hr.2
    have Dc : DiffContOnCl ℂ A (ball 0 r) :=
      ⟨D.mono (subset_closure.trans hR), D.continuousOn.mono hR⟩
    have hci : CircleIntegrable A 0 r :=
      (D.continuousOn.mono (sphere_subset_closedBall.trans
        (by rw [←closure_ball _ hr.1.ne']; exact hR))).circleIntegrable hr.1.le
    have E := Complex.imCLM.circleAverage_comp_comm hci
    change Real.circleAverage (fun w=>(A w).im) 0 r=(Real.circleAverage A 0 r).im at E
    have Dc' : DiffContOnCl ℂ A (ball 0 |r|) := by rwa [abs_of_pos hr.1]
    rw [Dc'.circleAverage] at E
    simpa only [A,Function.comp_apply,cayley_zero] using E
  have hA : ∀ᶠ r : ℝ in l, r∈Ioo (0:ℝ) 1 := self_mem_nhdsWithin
  have hLim (θ : ℝ) (hθ : circleMap 0 1 θ≠1) : Tendsto (fun r=>φ r θ) l (𝓝 0) := by
    let v := circleMap (0:ℂ) 1 θ
    let Bmap := fun r : ℝ=>lowerCayley z (circleMap 0 r θ)
    have vn : ‖v‖=1 := by simp [v,norm_circleMap_zero]
    have hi : (lowerCayley z v).im=0 := by rw [cayley_imaginary,vn]; norm_num
    have hre : ((lowerCayley z v).re:ℂ)=lowerCayley z v := by
      apply Complex.ext
      · simp
      · simp [hi]
    have c0 : ContinuousAt (fun r : ℝ=>circleMap (0:ℂ) r θ) 1 := by
      simp only [circleMap_zero]; fun_prop
    have c1 : ContinuousAt (lowerCayley z) v := by
      unfold lowerCayley
      fun_prop (disch := exact sub_ne_zero.mpr hθ.symm)
    have cb : ContinuousAt Bmap 1 := show ContinuousAt (lowerCayley z ∘ fun r : ℝ=>circleMap 0 r θ) 1 from
      ContinuousAt.comp_of_eq c1 c0 (show circleMap 0 1 θ=v from rfl)
    have k : Tendsto Bmap l (𝓝[Lower] (lowerCayley z v)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨cb.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [hA] with r hr
      apply maps
      simpa [mem_ball,dist_zero_right,norm_circleMap_zero,abs_of_pos hr.1] using hr.2
    have T := hTr (lowerCayley z v).re
    rw [hre] at T
    exact T.comp k
  have hV : Tendsto (fun r=>∫ θ, φ r θ ∂(volume.restrict d))
      l (𝓝 (∫ _ : ℝ, (0:ℝ) ∂(volume.restrict d))) := by
    have hFinite : (volume : Measure ℝ) d < ⊤ :=
      (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict d)
      (fun _=>B) ?_ ?_ (integrableOn_const hFinite.ne) ?_
    · filter_upwards [hA] with r hr
      have H (θ : ℝ) : circleMap 0 r θ ∈ ball (0:ℂ) 1 := by
        simpa [mem_ball,dist_zero_right,norm_circleMap_zero,abs_of_pos hr.1] using hr.2
      have Cθ : Continuous (fun θ : ℝ=>circleMap (0:ℂ) r θ) := by
        simp only [circleMap_zero]; fun_prop
      have P : Continuous (φ r) := Complex.continuous_im.comp
        (D.continuousOn.comp_continuous Cθ H)
      exact P.aestronglyMeasurable
    · filter_upwards [hA] with r hr
      exact ae_of_all _ fun θ => by
        have H : circleMap 0 r θ ∈ ball (0:ℂ) 1 := by
          simpa [mem_ball,dist_zero_right,norm_circleMap_zero,abs_of_pos hr.1] using hr.2
        simpa only [φ,A,Function.comp_apply,Real.norm_eq_abs] using hB _ (maps H)
    · have he : ∀ᵐ θ : ℝ ∂volume, circleMap 0 1 θ≠1 := by
        rw [ae_iff]
        simpa only [not_not] using ray_exceptions_countable.measure_zero (volume : Measure ℝ)
      exact (ae_restrict_of_ae he).mono hLim
  have E : (fun r=> (2*Real.pi)⁻¹*(∫ θ,φ r θ ∂(volume.restrict d))) =ᶠ[l] fun _=>(F z).im := by
    filter_upwards [hA] with r hr
    simpa only [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le,d,φ]
      using C r hr
  have M : Tendsto (fun _ : ℝ=>(F z).im) l (𝓝 0) := by
    have T := hV.const_mul (2*Real.pi)⁻¹
    simp only [integral_zero,mul_zero] at T
    exact T.congr' E
  exact tendsto_nhds_unique tendsto_const_nhds M

#print axioms imaginary_lower_unique_boundary_only
end SAQG.Release.Section33
