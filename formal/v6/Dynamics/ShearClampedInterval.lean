import Release.Boundary
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Stieltjes normalization of the clamped jump in §15.1. The
integrand carries y² from the original shear observable, so ordinary
first-moment integrability is not assumed. Positivity of atom
weights is retained by interval inversion, not an a.c. ansatz. -/
namespace SAQG.Full.Dynamics.ShearClampedInterval
open MeasureTheory Set Filter SAQG.Release
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 690000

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

private theorem weighted_clamped_interval_bound (l r y ε : ℝ)
    (L : 0≤l) (R : l<r) (Y : 0≤y) (E : 0<ε) (E' : ε≤1) :
    y^2*intervalKernel l r ε y≤(2*r)^2*Real.pi+4*(r-l) := by
  have r0 : 0<r := L.trans_lt R
  by_cases B : y≤2*r
  · calc
      _≤(2*r)^2*Real.pi :=
        mul_le_mul (pow_le_pow_left₀ Y B 2) (intervalKernel_le_pi l r ε y E)
          (intervalKernel_nonneg l r ε y E) (sq_nonneg _)
      _≤_ := by linarith
  · have J : ∀ t∈Ioc l r, y^2*Boundary.poisson t ε y≤4*ε := by
      intro t T
      have HY : y/2≤y-t := by linarith [T.2]
      have HS : (y/2)^2≤(y-t)^2 := pow_le_pow_left₀ (by positivity) HY 2
      have den : 0<(y-t)^2+ε^2 := by positivity
      unfold Boundary.poisson
      rw [←mul_div_assoc,div_le_iff₀ den]
      have U : y^2≤4*((y-t)^2+ε^2) := by nlinarith [sq_nonneg ε]
      nlinarith only [mul_le_mul_of_nonneg_right U E.le]
    have I : IntegrableOn (fun t => y^2*Boundary.poisson t ε y) (Ioc l r) :=
      (poisson_full_integrable y ε E).integrableOn.const_mul _
    have Q := setIntegral_mono_on I (integrableOn_const (by simp)) measurableSet_Ioc J
    unfold intervalKernel
    rw [←integral_const_mul]
    calc
      _≤∫ t in Ioc l r,4*ε := Q
      _=(r-l)*(4*ε) := by simp [R.le]
      _≤_ := by nlinarith [mul_le_mul_of_nonneg_left E' (sub_nonneg.2 R.le),
        mul_nonneg (sq_nonneg (2*r)) Real.pi_pos.le]

/-- For any finite positive clamped inertia measure μ, including atomic
and mixed cases with infinite ∫y dμ, the half-jump integrated over an
interval reads π times the true y²-weighted inertia there. This is the
integral/atomic interpretation of ρ ds = 2π y² dμ, without assuming a
density. The constant f∞ does not contribute to the distributional cut.
The endpoints are chosen away from atoms. -/
theorem clamped_weighted_absorption_interval (μ : Measure ℝ) [IsFiniteMeasure μ]
    (l r c : ℝ) (L : 0≤l) (R : l<r) (Y : ∀ᵐ y ∂μ,0≤y) (Hl : μ {l}=0) (Hr : μ {r}=0) :
    Tendsto (fun ε=>ε*c*(r-l)+∫ y,y^2*intervalKernel l r ε y ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi*∫ y in Ioc l r,y^2 ∂μ)) := by
  let f (ε y : ℝ) := y^2*intervalKernel l r ε y
  let g : ℝ→ℝ := (Ioc l r).indicator (fun y=>Real.pi*y^2)
  have G : ∀ᵐ y ∂μ,Tendsto (fun ε=>f ε y) (𝓝[>] (0:ℝ)) (𝓝 (g y)) := by
    have lNe : ∀ᵐ y ∂μ,y≠l := by simpa [ae_iff] using Hl
    have rNe : ∀ᵐ y ∂μ,y≠r := by simpa [ae_iff] using Hr
    filter_upwards [lNe,rNe] with y yL yR
    have H := (intervalKernel_tendsto l r y R yL yR).const_mul (y^2)
    convert H using 2
    by_cases W : y∈Ioc l r <;> simp [g,W,mul_comm]
  have F : Tendsto (fun ε=>∫ y,f ε y ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫ y,g y ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound:=fun _=>(2*r)^2*Real.pi+4*(r-l))
    · exact .of_forall fun ε=>((measurable_id.pow_const 2).mul
        (intervalKernel_measurable l r ε)).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with ε E
      filter_upwards [Y] with y YY
      unfold f
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (intervalKernel_nonneg l r ε y E.1))]
      exact weighted_clamped_interval_bound l r y ε L R YY E.1 E.2
    · exact integrable_const _
    · exact G
  have C : Tendsto (fun ε : ℝ=>ε*c*(r-l)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have J : Tendsto (fun y : ℝ=>y) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using (J.mul_const c).mul_const (r-l)
  have E : (∫ y,g y ∂μ)=Real.pi*∫ y in Ioc l r,y^2 ∂μ := by
    unfold g
    rw [integral_indicator measurableSet_Ioc,integral_const_mul]
  simpa only [zero_add,E] using C.add F

private theorem lower_denominator_re (s ε y : ℝ) : (Boundary.denominator s ε y).re=y-s := by
  simp [Boundary.denominator,Complex.mul_re]
private theorem lower_denominator_im (s ε y : ℝ) : (Boundary.denominator s ε y).im= -ε := by
  simp [Boundary.denominator,Complex.mul_im]

def clampedLawComplex (μ : Measure ℝ) (c : ℝ) (z : ℂ) : ℂ :=
  (c:ℂ)*z+∫ y : ℝ,z*((y:ℂ)/((y:ℂ)+z)) ∂μ

private theorem lower_law_integrand_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (s ε : ℝ) (E : 0<ε) :
    let z := Boundary.denominator s ε 0
    Integrable (fun y : ℝ => z*((y:ℂ)/((y:ℂ)+z))) μ := by
  intro z
  have M : Measurable (fun y : ℝ => z*((y:ℂ)/((y:ℂ)+z))) := by fun_prop
  refine (integrable_const (‖z‖*(1+‖z‖/ε))).mono' M.aestronglyMeasurable ?_
  refine .of_forall (fun y=>?_ )
  have Z : ((y:ℂ)+z).im = -ε := by
    unfold z
    rw [Complex.add_im,Complex.ofReal_im,lower_denominator_im,zero_add]
  have N : ε≤‖(y:ℂ)+z‖ := by
    simpa only [Z,abs_neg,abs_of_pos E] using Complex.abs_im_le_norm ((y:ℂ)+z)
  have G : (y:ℂ)+z≠0 := fun H=>by
    have T := E.trans_le N
    rw [H,norm_zero] at T
    exact lt_irrefl _ T
  have Q : (y:ℂ)/((y:ℂ)+z)=1-z/((y:ℂ)+z) := by field_simp [G]; ring
  rw [norm_mul,Q]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _≤1+‖z/((y:ℂ)+z)‖ := by simpa only [norm_one] using norm_sub_le (1:ℂ) _
    _≤_ := by
      rw [norm_div]
      exact add_le_add_right (div_le_div_of_nonneg_left (norm_nonneg z) E N) 1

private theorem lower_law_integrand_im (s ε y : ℝ) (E : 0<ε) :
    let z := Boundary.denominator s ε 0
    (z*((y:ℂ)/((y:ℂ)+z))).im= -(y^2*Boundary.poisson s ε y) := by
  intro z
  have T : (y:ℂ)+z=Boundary.denominator s ε y := by
    unfold z Boundary.denominator
    push_cast
    ring
  have D : (y:ℂ)+z≠0 := by
    rw [T]
    intro H
    have P := congrArg Complex.im H
    rw [lower_denominator_im,Complex.zero_im] at P
    linarith
  have Q : z*((y:ℂ)/((y:ℂ)+z))=(y:ℂ)-((y^2:ℝ):ℂ)/((y:ℂ)+z) := by
    push_cast
    field_simp [D]
    ring
  rw [Q,T,Complex.sub_im,Complex.ofReal_im,zero_sub]
  simp [div_eq_mul_inv,Complex.mul_im,Complex.inv_im,Complex.normSq_apply,
    lower_denominator_re,lower_denominator_im,Boundary.poisson,pow_two]

private theorem lower_clamped_im_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (c s ε : ℝ) (E : 0<ε) :
    -(clampedLawComplex μ c (Boundary.denominator s ε 0)).im=
      ε*c+∫ y,y^2*Boundary.poisson s ε y ∂μ := by
  let z := Boundary.denominator s ε 0
  have I := lower_law_integrand_integrable μ s ε E
  have W (y : ℝ) := lower_law_integrand_im s ε y E
  have H := Complex.imCLM.integral_comp_comm I
  simp only [Complex.imCLM_apply] at H
  have Int : (∫ y : ℝ, (z*((y:ℂ)/((y:ℂ)+z))).im ∂μ)=
      -(∫ y,y^2*Boundary.poisson s ε y ∂μ) := by
    rw [←integral_neg]
    exact integral_congr_ae (.of_forall W)
  unfold clampedLawComplex
  rw [Complex.add_im,←H,Int,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    lower_denominator_im,zero_mul,add_zero]
  ring

private theorem clamped_fubini_kernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    (l r ε : ℝ) (_L : 0≤l) (_R : l<r) (Y : ∀ᵐ y ∂μ,0≤y) (E : 0<ε) :
    (∫ t in Ioc l r,∫ y,y^2*Boundary.poisson t ε y ∂μ)=∫ y,y^2*intervalKernel l r ε y ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioc l r)
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  let f (p : ℝ×ℝ) := p.2^2*Boundary.poisson p.1 ε p.2
  have MF : Measurable f := by unfold f Boundary.poisson; fun_prop
  have I : Integrable f (ν.prod μ) := by
    refine (integrable_const ((2*r)^2/ε+4*ε)).mono' MF.aestronglyMeasurable ?_
    have MM : MeasurableSet {p : ℝ×ℝ | p.1∈Ioc l r ∧ 0≤p.2} :=
      (measurableSet_Ioc.preimage measurable_fst).inter (measurableSet_Ici.preimage measurable_snd)
    have J : ∀ᵐ p ∂ν.prod μ, p.1∈Ioc l r ∧ 0≤p.2 := by
      apply (Measure.ae_prod_iff_ae_ae MM).2
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (s:=Ioc l r) measurableSet_Ioc] with t T
      exact Y.mono fun _ U=>⟨T,U⟩
    filter_upwards [J] with p P
    unfold f
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (poisson_nonneg _ _ _ E))]
    have Z : 0<(p.2-p.1)^2+ε^2 := by positivity
    by_cases S : p.2≤2*r
    · have h : Boundary.poisson p.1 ε p.2≤ε⁻¹ := by
        unfold Boundary.poisson
        rw [div_le_iff₀ Z, mul_comm, ←div_eq_mul_inv, le_div_iff₀ E]
        nlinarith [sq_nonneg (p.2-p.1)]
      exact (mul_le_mul (pow_le_pow_left₀ P.2 S 2) h (poisson_nonneg _ _ _ E) (sq_nonneg _)).trans
        (by rw [div_eq_mul_inv]; exact le_add_of_nonneg_right (by positivity))
    · have h : p.2/2≤p.2-p.1 := by linarith [P.1.2]
      have B := pow_le_pow_left₀ (div_nonneg P.2 (by norm_num : (0:ℝ)≤2)) h 2
      have U : p.2^2≤4*((p.2-p.1)^2+ε^2) := by nlinarith [sq_nonneg ε]
      have H : p.2^2*Boundary.poisson p.1 ε p.2≤4*ε := by
        unfold Boundary.poisson
        rw [←mul_div_assoc,div_le_iff₀ Z]
        nlinarith only [mul_le_mul_of_nonneg_right U E.le]
      exact H.trans (le_add_of_nonneg_left (by positivity))
  change (∫ t,∫ y,f (t,y) ∂μ ∂ν)=_
  rw [integral_integral_swap I]
  apply integral_congr_ae
  exact .of_forall fun y=>by simp only [f,integral_const_mul,intervalKernel,ν]

/-- Distributional boundary law of the original K. The lower-lip
observable is ρ=-2 Im K, so the exact factor on μ is 2π y². -/
theorem actual_clamped_interval_jump_normalization (μ : Measure ℝ) [IsFiniteMeasure μ]
    (l r c : ℝ) (L : 0≤l) (R : l<r) (Y : ∀ᵐ y ∂μ,0≤y) (Hl : μ {l}=0) (Hr : μ {r}=0) :
    Tendsto (fun ε=>∫ t in Ioc l r,-2*(clampedLawComplex μ c (Boundary.denominator t ε 0)).im)
      (𝓝[>] (0:ℝ)) (𝓝 (2*Real.pi*∫ y in Ioc l r,y^2 ∂μ)) := by
  have H := (clamped_weighted_absorption_interval μ l r c L R Y Hl Hr).const_mul 2
  rw [←mul_assoc] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hε
  have E : 0<ε := hε
  rw [←clamped_fubini_kernel μ l r ε L R Y E]
  simp_rw [show ∀ t:ℝ,-2*(clampedLawComplex μ c (Boundary.denominator t ε 0)).im =
      2*(ε*c+∫ y,y^2*Boundary.poisson t ε y ∂μ) by
    intro t
    rw [←lower_clamped_im_eq μ c t ε E]
    ring]
  rw [integral_const_mul]
  congr 1
  have I : Integrable (fun t : ℝ=>∫ y,y^2*Boundary.poisson t ε y ∂μ) ((volume:Measure ℝ).restrict (Ioc l r)) := by
    have U : Measurable (fun t : ℝ=>∫ y,y^2*Boundary.poisson t ε y ∂μ) := by
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right
      have A : Measurable (fun p : ℝ×ℝ=>p.2^2*Boundary.poisson p.1 ε p.2) := by unfold Boundary.poisson; fun_prop
      exact A.stronglyMeasurable
    -- The same integrability already proved for the product in the
    -- Fubini estimate below is used for the constant part of the jump.
    have C : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc l r)), ‖∫ y,y^2*Boundary.poisson t ε y ∂μ‖≤
        μ.real univ*((2*r)^2/ε+4*ε) := by
      filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Ioc l r) measurableSet_Ioc] with t T
      rw [mul_comm (μ.real univ)]
      apply norm_integral_le_of_norm_le_const
      filter_upwards [Y] with y Y
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (poisson_nonneg t ε y E))]
      have Z : 0<(y-t)^2+ε^2 := by positivity
      by_cases S : y≤2*r
      · have h : Boundary.poisson t ε y≤ε⁻¹ := by
          unfold Boundary.poisson
          rw [div_le_iff₀ Z,mul_comm,←div_eq_mul_inv,le_div_iff₀ E]
          nlinarith [sq_nonneg (y-t)]
        exact (mul_le_mul (pow_le_pow_left₀ Y S 2) h (poisson_nonneg t ε y E) (sq_nonneg _)).trans
          (by rw [div_eq_mul_inv]; exact le_add_of_nonneg_right (by positivity))
      · have h : y/2≤y-t := by linarith [T.2]
        have B := pow_le_pow_left₀ (show 0≤y/2 by positivity) h 2
        have U : y^2≤4*((y-t)^2+ε^2) := by nlinarith [sq_nonneg ε]
        have H : y^2*Boundary.poisson t ε y≤4*ε := by
          unfold Boundary.poisson
          rw [←mul_div_assoc,div_le_iff₀ Z]
          nlinarith only [mul_le_mul_of_nonneg_right U E.le]
        exact H.trans (le_add_of_nonneg_left (by positivity))
    exact (integrable_const _).mono' U.aestronglyMeasurable C
  rw [integral_add (integrable_const _) I, setIntegral_const, smul_eq_mul]
  simp [R.le,mul_comm]
  
#print axioms clamped_weighted_absorption_interval
#print axioms actual_clamped_interval_jump_normalization
end
end SAQG.Full.Dynamics.ShearClampedInterval
