import Release.Boundary
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Stieltjes inversion on a bounded interval for an actual positive
measure with finite weighted tail, not an assumed absolutely continuous law. -/
namespace SAQG.Release.ReleasedIntervalInversion
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 550000

private theorem poisson_nonneg (s ε y : ℝ) (he : 0 < ε) :
    0 ≤ Boundary.poisson s ε y := by unfold Boundary.poisson; positivity

private theorem poisson_symm (s ε y : ℝ) :
    Boundary.poisson s ε y = Boundary.poisson y ε s := by
  unfold Boundary.poisson
  congr 1
  ring

private theorem poisson_full_integral (y ε : ℝ) (he : 0 < ε) :
    (∫ s : ℝ, Boundary.poisson s ε y) = Real.pi := by
  simp_rw [poisson_symm _ ε y]
  simpa using (Boundary.poisson_scale (fun _ => 1) y ε he).trans
    (by simp)

private theorem poisson_full_integrable (y ε : ℝ) (he : 0 < ε) :
    Integrable (fun s : ℝ => Boundary.poisson s ε y) := by
  apply Integrable.of_integral_ne_zero
  rw [poisson_full_integral y ε he]
  exact Real.pi_ne_zero

/-- Integrate the regularized lower-lip kernel over the true interval. -/
def intervalKernel (l r ε y : ℝ) : ℝ :=
  ∫ s in Ioc l r, Boundary.poisson s ε y

private theorem intervalKernel_nonneg (l r ε y : ℝ) (he : 0 < ε) :
    0 ≤ intervalKernel l r ε y := integral_nonneg (fun s => poisson_nonneg s ε y he)

private theorem intervalKernel_le_pi (l r ε y : ℝ) (he : 0 < ε) :
    intervalKernel l r ε y ≤ Real.pi := by
  rw [← poisson_full_integral y ε he]
  exact setIntegral_le_integral (poisson_full_integrable y ε he)
    (ae_of_all _ fun s => poisson_nonneg s ε y he)

private theorem intervalKernel_measurable (l r ε : ℝ) :
    Measurable (intervalKernel l r ε) := by
  unfold intervalKernel
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (show Measurable (fun p : ℝ × ℝ => Boundary.poisson p.2 ε p.1) by
    unfold Boundary.poisson
    fun_prop).stronglyMeasurable

private theorem intervalKernel_tendsto (l r y : ℝ) (hlr : l < r)
    (hl : y ≠ l) (hr : y ≠ r) :
    Tendsto (fun ε : ℝ => intervalKernel l r ε y) (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi*((Ioc l r).indicator (fun _ => (1:ℝ)) y))) := by
  let f := (Ioc l r).indicator (fun _ => (1:ℝ))
  have hc : ContinuousAt f y := by
    apply (continuous_const : Continuous fun _ : ℝ => (1:ℝ)).continuousOn.continuousAt_indicator
    rw [frontier_Ioc hlr]
    simp [hl,hr]
  apply (Boundary.poisson_tendsto f y 1 _ (measurable_const.indicator measurableSet_Ioc) hc).congr'
  · exact .of_forall fun ε => by
      unfold f intervalKernel
      simp_rw [← indicator_mul_left, one_mul, integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (ae_of_all _ fun q => poisson_symm y ε q)
  · intro q
    by_cases hq : q ∈ Ioc l r <;> simp [f,hq]

private def cutoff (l r : ℝ) : ℝ := 2*(|l|+|r|+1)

private theorem poisson_weight_bound (l r ε y s : ℝ) (he : 0 < ε) (hy : 0 ≤ y)
    (hs : s ∈ Ioc l r) :
    (1+y)*Boundary.poisson s ε y ≤ (1+cutoff l r)/ε + 8*ε := by
  have hD : 0 < (y-s)^2+ε^2 := by positivity
  have hR : 2 ≤ cutoff l r := by unfold cutoff; linarith [abs_nonneg l,abs_nonneg r]
  by_cases h : y ≤ cutoff l r
  · have h1 : Boundary.poisson s ε y ≤ ε⁻¹ := by
      unfold Boundary.poisson
      rw [div_le_iff₀ hD, mul_comm, ← div_eq_mul_inv, le_div_iff₀ he]
      nlinarith [sq_nonneg (y-s)]
    calc
      _ ≤ (1+cutoff l r)*ε⁻¹ :=
        mul_le_mul (by linarith) h1 (poisson_nonneg s ε y he) (by positivity)
      _ ≤ _ := by rw [div_eq_mul_inv]; linarith
  · have hyR : cutoff l r < y := lt_of_not_ge h
    have hs' : s ≤ r := hs.2
    have hr' := le_abs_self r
    have hy2 : y/2 ≤ y-s := by
      unfold cutoff at hyR
      linarith [abs_nonneg l]
    have hy1 : 1 ≤ y := by linarith
    have hds : y^2/4 ≤ (y-s)^2 := by nlinarith [sq_nonneg (y-s-y/2)]
    have hpoly : 1+y ≤ 8*((y-s)^2+ε^2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (by positivity : 0 ≤ y),sq_nonneg ε]
    have h2 : (1+y)*Boundary.poisson s ε y ≤ 8*ε := by
      unfold Boundary.poisson
      rw [← mul_div_assoc,div_le_iff₀ hD]
      nlinarith [mul_le_mul_of_nonneg_right hpoly he.le]
    exact h2.trans (by linarith [show 0 ≤ (1+cutoff l r)/ε by positivity])

private theorem intervalKernel_weight_bound (l r ε y : ℝ) (hlr : l < r)
    (he : 0 < ε) (hε : ε ≤ 1) (hy : 0 ≤ y) :
    (1+y)*intervalKernel l r ε y ≤ (1+cutoff l r)*Real.pi+8*(r-l) := by
  have hR : 2 ≤ cutoff l r := by unfold cutoff; linarith [abs_nonneg l,abs_nonneg r]
  by_cases h : y ≤ cutoff l r
  · calc
      _ ≤ (1+cutoff l r)*Real.pi :=
        mul_le_mul (by linarith) (intervalKernel_le_pi l r ε y he)
          (intervalKernel_nonneg l r ε y he) (by positivity)
      _ ≤ _ := by linarith
  · have hyR : cutoff l r < y := lt_of_not_ge h
    have hInt (s : ℝ) (hs : s ∈ Ioc l r) : (1+y)*Boundary.poisson s ε y ≤ 8*ε := by
      have hD : 0 < (y-s)^2+ε^2 := by positivity
      have hs' : s ≤ r := hs.2
      have hr' := le_abs_self r
      have hy2 : y/2 ≤ y-s := by unfold cutoff at hyR; linarith [abs_nonneg l]
      have hy1 : 1 ≤ y := by linarith
      have hds : y^2/4 ≤ (y-s)^2 := by nlinarith [sq_nonneg (y-s-y/2)]
      have hpoly : 1+y ≤ 8*((y-s)^2+ε^2) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (by positivity : 0 ≤ y),sq_nonneg ε]
      unfold Boundary.poisson
      rw [← mul_div_assoc,div_le_iff₀ hD]
      nlinarith [mul_le_mul_of_nonneg_right hpoly he.le]
    have hi : IntegrableOn (fun s => (1+y)*Boundary.poisson s ε y) (Ioc l r) :=
      (poisson_full_integrable y ε he).integrableOn.const_mul (1+y)
    have hmono := setIntegral_mono_on hi (integrableOn_const (by simp))
      measurableSet_Ioc hInt
    unfold intervalKernel
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ s in Ioc l r, 8*ε := hmono
      _ = (r-l)*(8*ε) := by simp [hlr.le]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hε (sub_nonneg.mpr hlr.le),
        mul_nonneg (show 0 ≤ 1+cutoff l r by linarith) Real.pi_pos.le]

/-- Positive measures with the physical finite inverse moment are locally finite. -/
theorem weightedTail_locallyFinite (N : Measure ℝ)
    (hN : ∀ᵐ y ∂N, 0 ≤ y) (hi : Integrable (fun y : ℝ => (y+1)⁻¹) N) :
    IsLocallyFiniteMeasure N := by
  constructor
  intro x
  let A := Ioo (x-1) (x+1)
  refine ⟨A,Ioo_mem_nhds (by linarith) (by linarith),?_⟩
  have hm : ∀ᵐ y ∂N.restrict A, y ∈ A := ae_restrict_mem measurableSet_Ioo
  have hn := ae_restrict_of_ae hN (s := A)
  have h₁ : IntegrableOn (fun _ : ℝ => (1:ℝ)) A N := by
    apply (hi.const_mul (2+|x|)).integrableOn.mono' aestronglyMeasurable_const
    filter_upwards [hm,hn] with y hy hy₀
    have hy₁ : y < x+1 := hy.2
    rw [norm_one, ← div_eq_mul_inv, le_div_iff₀ (show 0 < y+1 by linarith),one_mul]
    linarith [le_abs_self x]
  exact ((integrableOn_const_iff (by finiteness)).1 h₁).resolve_left (by simp)

private theorem intervalKernel_swap (N : Measure ℝ) [SFinite N]
    (hN : ∀ᵐ y ∂N, 0 ≤ y) (hi : Integrable (fun y : ℝ => (y+1)⁻¹) N)
    (l r ε : ℝ) (he : 0 < ε) :
    (∫ s in Ioc l r, ∫ y : ℝ, Boundary.poisson s ε y ∂N) =
      ∫ y : ℝ, intervalKernel l r ε y ∂N := by
  let V := volume.restrict (Ioc l r)
  let C := (1+cutoff l r)/ε + 8*ε
  have hV : Integrable (fun _ : ℝ => (1:ℝ)) V := integrableOn_const (by simp)
  have hF : Integrable (fun p : ℝ×ℝ => Boundary.poisson p.1 ε p.2) (V.prod N) := by
    apply (hV.mul_prod (hi.const_mul C)).mono'
    · exact (show Measurable (fun p : ℝ×ℝ => Boundary.poisson p.1 ε p.2) by
        unfold Boundary.poisson; fun_prop).aestronglyMeasurable
    · have hs : ∀ᵐ s ∂V, s ∈ Ioc l r := ae_restrict_mem measurableSet_Ioc
      have hp : ∀ᵐ p ∂V.prod N, p ∈ (Ioc l r) ×ˢ Ici (0:ℝ) :=
        (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ici)).2
          (hs.mono (fun s hs => hN.mono (fun y hy => ⟨hs,hy⟩)))
      filter_upwards [hp] with p hp
      have hy : 0 ≤ p.2 := hp.2
      have hh := poisson_weight_bound l r ε p.2 p.1 he hy hp.1
      simp only [one_mul]
      rw [Real.norm_eq_abs,abs_of_nonneg (poisson_nonneg _ ε _ he),
        ← div_eq_mul_inv,le_div_iff₀ (show 0 < p.2+1 by linarith)]
      simpa [C,mul_comm,add_comm] using hh
  exact integral_integral_swap hF

/-- Recover the actual interval mass as a lower-lip weak limit. The two
endpoints must have zero mass; no regularity or density inside is assumed. -/
theorem interval_stieltjes_inversion (N : Measure ℝ)
    (hN : ∀ᵐ y ∂N, 0 ≤ y) (hi : Integrable (fun y : ℝ => (y+1)⁻¹) N)
    (l r : ℝ) (hlr : l < r) (hL : N {l} = 0) (hR : N {r} = 0) :
    Tendsto (fun ε : ℝ => ∫ s in Ioc l r, ∫ y : ℝ, Boundary.poisson s ε y ∂N)
      (𝓝[>] (0:ℝ)) (𝓝 (Real.pi*N.real (Ioc l r))) := by
  have hfinite := weightedTail_locallyFinite N hN hi
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have he₁ : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num))
  let C := (1+cutoff l r)*Real.pi+8*(r-l)
  have hLim : Tendsto (fun ε : ℝ => ∫ y : ℝ, intervalKernel l r ε y ∂N)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y : ℝ, Real.pi*((Ioc l r).indicator (fun _ => (1:ℝ)) y) ∂N)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun y : ℝ => C*(y+1)⁻¹)
    · exact .of_forall fun ε => (intervalKernel_measurable l r ε).aestronglyMeasurable
    · filter_upwards [he,he₁] with ε hε₀ hε₁
      filter_upwards [hN] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg (intervalKernel_nonneg l r ε y hε₀),
        ← div_eq_mul_inv,le_div_iff₀ (show 0 < y+1 by linarith)]
      simpa [C,mul_comm,add_comm] using intervalKernel_weight_bound l r ε y hlr hε₀ hε₁ hy
    · exact hi.const_mul C
    · have hL' : ∀ᵐ y ∂N, y ≠ l := by simpa [ae_iff] using hL
      have hR' : ∀ᵐ y ∂N, y ≠ r := by simpa [ae_iff] using hR
      filter_upwards [hL',hR'] with y hyL hyR
      exact intervalKernel_tendsto l r y hlr hyL hyR
  rw [integral_const_mul,integral_indicator measurableSet_Ioc,integral_const,smul_eq_mul,mul_one] at hLim
  simp only [Measure.real,Measure.restrict_apply_univ] at hLim ⊢
  exact hLim.congr' (he.mono fun ε hε => (intervalKernel_swap N hN hi l r ε hε).symm)

#print axioms weightedTail_locallyFinite
#print axioms interval_stieltjes_inversion

end
end SAQG.Release.ReleasedIntervalInversion
