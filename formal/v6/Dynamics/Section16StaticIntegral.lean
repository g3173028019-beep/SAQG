import Dynamics.Section16StaticTrace
import Dynamics.StaticGuide

/-! Exact half-line FTC on the measured static density of §16.
This is the original guide J and common-shift trace, not a fitted
coefficient or the §20 unequal-pair extrapolation. -/
namespace SAQG.Full.Dynamics.Section16StaticIntegral
open MeasureTheory Set Filter SAQG.Quantum
open SAQG.Full.Dynamics.Section16StaticTrace
open scoped Topology Interval
noncomputable section
set_option maxHeartbeats 950000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem inverse_square_tail (δ : ℝ) (hd : 0<δ) :
    IntegrableOn (fun l : ℝ=>((l+δ)^2)⁻¹) (Ioi 0) := by
  let f := fun l : ℝ=>(l^2)⁻¹
  have hm : (fun t : ℝ=>t+δ) '' Ioi 0=Ioi δ := by
    ext t; constructor
    · rintro ⟨x,hx,rfl⟩
      exact lt_add_of_pos_left δ (show 0<x from hx)
    · intro ht
      exact ⟨t-δ,by change 0<t-δ; linarith [show δ<t from ht],sub_add_cancel _ _⟩
  have hF := (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hd).congr_fun
    (g:=f) (fun t ht => by
      unfold f
      change t ^ (-2:ℝ)=(t^2)⁻¹
      rw [Real.rpow_neg (by linarith [show δ<t from ht]),Real.rpow_two]) measurableSet_Ioi
  have hD : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt (fun t : ℝ => t+δ) (1:ℝ) (Ioi 0) t :=
    fun t _ => by simpa using ((hasDerivAt_id t).add_const δ).hasDerivWithinAt
  have hInj : InjOn (fun t : ℝ=>t+δ) (Ioi 0) := (add_left_injective δ).injOn
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hD hInj f).1 (hm.symm ▸ hF)
  simpa [f] using h

omit [DecidableEq ι] in
theorem actual_static_density_bounds (S : SpectralPort ι) (x a b δ l : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<δ) (hl : 0≤l)
    (hg : ∀ i, δ≤S.mass i^2) :
    0≤staticDensity S.dynamics x a b l ∧
      staticDensity S.dynamics x a b l≤a*b*((l+δ)^2)⁻¹ := by
  let T := S.T l
  have hT₀ : 0≤T := by dsimp [T]; unfold SpectralPort.T; positivity
  have hT₁ : T≤(l+δ)⁻¹ := by
    have h := (compressedPort_bound S.dynamics 0 l δ le_rfl hl hd (S.dynamics_gap δ hg)).2
    simpa only [compressedPort,zero_mul,zero_add,add_zero,div_one,S.dynamics_T,T] using h
  let Den := (1+x*T)*(1+(x+a+b)*T)
  have hA : 1≤1+x*T := by nlinarith [mul_nonneg hx hT₀]
  have hB : 1≤1+(x+a+b)*T := by nlinarith [mul_nonneg (show 0≤x+a+b by positivity) hT₀]
  have hD : 1≤Den := by
    have H := mul_le_mul hA hB zero_le_one (le_trans zero_le_one hA)
    simpa only [one_mul,Den] using H
  have hDp : 0<Den := zero_lt_one.trans_le hD
  have he : staticDensity S.dynamics x a b l=Real.log (1+a*b*T^2/Den) := by
    unfold staticDensity
    rw [S.dynamics_T]
    change Real.log (((1+(x+a)*T)*(1+(x+b)*T))/Den)=_
    congr 1
    field_simp [hDp.ne']
    dsimp [Den]
    ring
  rw [he]
  have h0 : 0≤a*b*T^2/Den := by positivity
  refine ⟨Real.log_nonneg (by linarith),?_⟩
  calc
    _ ≤ (1+a*b*T^2/Den)-1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = a*b*T^2/Den := by ring
    _ ≤ a*b*T^2 := (div_le_iff₀ hDp).2 (by
      have h := mul_le_mul_of_nonneg_left hD (show 0≤a*b*T^2 by positivity)
      simpa only [mul_one] using h)
    _ ≤ _ := by
      rw [← inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT₀ hT₁ 2) (mul_nonneg ha hb)

omit [DecidableEq ι] in
theorem actual_static_density_integrable (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    IntegrableOn (staticDensity S.dynamics x a b) (Ioi 0) := by
  have hM : Measurable (staticDensity S.dynamics x a b) := by
    have H : staticDensity S.dynamics x a b =
        fun l => Real.log (((1+(x+a)*S.T l)*(1+(x+b)*S.T l))/
          ((1+x*S.T l)*(1+(x+a+b)*S.T l))) := by
      funext l
      unfold staticDensity
      rw [S.dynamics_T]
    rw [H]
    unfold SpectralPort.T SpectralPort.alpha SpectralPort.beta
    fun_prop
  refine ((inverse_square_tail δ hd).const_mul (a*b)).mono' hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with l hl
  have h := actual_static_density_bounds S x a b δ l hx ha hb hd hl.le hg
  simpa only [Real.norm_of_nonneg h.1] using h.2

theorem entropy_rectangle_exact_tail (S : SpectralPort ι) (x a b δ t Λsq : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<δ) (ht : 0≤t) (hg : ∀ i, δ≤S.mass i^2) :
    entropyRectangle S x a b hx ha hb Λsq t = ∫ l in Ioi t, staticDensity S.dynamics x a b l := by
  have hI := ((actual_static_density_integrable S x a b δ hx ha hb hd hg).mono_set
    (Ioi_subset_Ioi ht)).neg
  have H := integral_Ioi_of_hasDerivAt_of_tendsto
    (entropy_rectangle_derivative S x a b hx ha hb Λsq t ht).continuousAt.continuousWithinAt
    (fun l hl=>entropy_rectangle_derivative S x a b hx ha hb Λsq l (ht.trans (mem_Ioi.1 hl).le))
    hI (entropy_rectangle_tends_zero S x a b hx ha hb Λsq)
  rw [integral_neg,zero_sub,neg_inj] at H
  exact H.symm

theorem literal_pole_static_inertia (S : SpectralPort ι) (M x a b δ Λsq : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    (M/(32*Real.pi^2))*entropyRectangle S x a b hx ha hb Λsq 0 =
      M*guideWorkJ S.dynamics x a b/(4*Real.pi) := by
  rw [entropy_rectangle_exact_tail S x a b δ 0 Λsq hx ha hb hd le_rfl hg]
  unfold guideWorkJ
  field_simp [Real.pi_ne_zero]
  ring

#print axioms actual_static_density_integrable
#print axioms entropy_rectangle_exact_tail
#print axioms literal_pole_static_inertia
end
end SAQG.Full.Dynamics.Section16StaticIntegral
