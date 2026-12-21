import Dynamics.Section16Reciprocal
import Dynamics.Section16StaticIntegral
import Dynamics.MixedPairMeasure

/-! The literal two nested integrals of source Eq. pole:both and their
strict Eq. pole:order. No use of the extra §20 Schur condition or the
unequal-pair chamber. -/
namespace SAQG.Full.Dynamics.Section16IntegratedOrder
open SAQG.Quantum SAQG.Full.Dynamics.Section16Reciprocal SAQG.Full.Dynamics.Section16StaticIntegral
open SAQG.Full.Dynamics.Section16StaticTrace
open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
set_option maxHeartbeats 1050000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem staticDensity_eq_literal_g (S : SpectralPort ι) (x a b l : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hl : 0≤l) :
    staticDensity S.dynamics x a b l=g a b (x+inversePort S l) := by
  have hm : moment S 1 l=S.T l := by
    rw [S.exact_positive_decomposition l hl]
    simp only [moment,pow_one,inverseGap,div_eq_mul_inv]
  have hT : 0<S.T l := hm ▸ moment_one_pos S l hl
  unfold staticDensity g
  rw [S.dynamics_T,inversePort_literal S l hl]
  dsimp only
  congr 1
  have H (c : ℝ) : 1+c*S.T l = (c+(S.T l)⁻¹)*S.T l := by
    rw [add_mul,inv_mul_cancel₀ hT.ne']
    ring
  rw [H x,H (x+a),H (x+b),H (x+a+b)]
  have p0 : 0<x+(S.T l)⁻¹ := add_pos_of_nonneg_of_pos hx (inv_pos.2 hT)
  have p1 : 0<x+(S.T l)⁻¹+a+b := by linarith
  have p2 : 0<x+a+b+(S.T l)⁻¹ := by linarith
  field_simp [hT.ne',p0.ne',p1.ne',p2.ne']
  ring

private theorem integral_lt_of_everywhere_ae_lt {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {f g : E→ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hμ : μ univ≠0) (h : ∀ᵐ x ∂μ, f x<g x) :
    (∫ x, f x ∂μ)<∫ x, g x ∂μ := by
  have hs : Function.support (fun x : E=>g x-f x) =ᵐ[μ] univ := by
    filter_upwards [h] with x hx
    simp [Function.mem_support,(sub_pos.mpr hx).ne']
  have H := (integral_pos_iff_support_of_nonneg_ae
    (h.mono (fun _ hx=>(sub_pos.mpr hx).le)) (hg.sub hf)).2
      (by rw [measure_congr hs]; exact pos_iff_ne_zero.2 hμ)
  rw [integral_sub hg hf] at H
  exact sub_pos.mp H

private theorem shift_Ioi (t : ℝ) : (fun l : ℝ=>l+t) '' Ioi 0=Ioi t := by
  ext l
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact lt_add_of_pos_left t (mem_Ioi.1 hl)
  · intro hl
    exact ⟨l-t,mem_Ioi.2 (sub_pos.mpr (mem_Ioi.1 hl)),sub_add_cancel _ _⟩

omit [DecidableEq ι] in
theorem shift_tail_integrable (S : SpectralPort ι) (x a b δ t : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<δ) (ht : 0≤t)
    (hg : ∀ i, δ≤S.mass i^2) :
    IntegrableOn (fun l=>staticDensity S.dynamics x a b (l+t)) (Ioi 0) := by
  have hI := (actual_static_density_integrable S x a b δ hx ha hb hd hg).mono_set (Ioi_subset_Ioi ht)
  have hD (l : ℝ) (_ : l∈Ioi 0) :
      HasDerivWithinAt (fun u : ℝ=>u+t) 1 (Ioi 0) l := ((hasDerivAt_id l).add_const t).hasDerivWithinAt
  have H := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hD
    (add_left_injective t).injOn (staticDensity S.dynamics x a b)).1
      ((shift_Ioi t).symm ▸ hI)
  simpa only [abs_one,one_smul] using H

def poleTail (S : SpectralPort ι) (x a b t : ℝ) : ℝ :=
  ∫ l in Ioi 0, staticDensity S.dynamics x a b (l+t)

def compTail (S : SpectralPort ι) (x a b t : ℝ) : ℝ :=
  ∫ l in Ioi 0, staticDensity S.dynamics (x+t) a b l

theorem literal_pole_tail_equals_common_shift (S : SpectralPort ι) (x a b δ t Λsq : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<δ) (ht : 0≤t) (hg : ∀ i, δ≤S.mass i^2) :
    poleTail S x a b t=entropyRectangle S x a b hx ha hb Λsq t := by
  have hD (l : ℝ) (_ : l∈Ioi 0) :
    HasDerivWithinAt (fun u : ℝ=>u+t) 1 (Ioi 0) l := ((hasDerivAt_id l).add_const t).hasDerivWithinAt
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hD
    (add_left_injective t).injOn (staticDensity S.dynamics x a b)
  rw [shift_Ioi t] at H
  rw [entropy_rectangle_exact_tail S x a b δ t Λsq hx ha hb hd ht hg]
  symm
  simpa only [abs_one,one_smul,poleTail] using H

omit [DecidableEq ι] in
theorem direct_tail_order (S : SpectralPort ι) (hspread : baseVisibleSpread S)
    (x a b δ t : ℝ) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ) (ht : 0<t)
    (hg : ∀ i, δ≤S.mass i^2) :
    0<poleTail S x a b t ∧ poleTail S x a b t<compTail S x a b t ∧
      compTail S x a b t<compTail S x a b 0 := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  have hμ : μ univ≠0 := by simp [μ]
  have hA := shift_tail_integrable S x a b δ t hx ha.le hb.le hd ht.le hg
  have hB := actual_static_density_integrable S (x+t) a b δ (by linarith) ha.le hb.le hd hg
  have hC := actual_static_density_integrable S x a b δ hx ha.le hb.le hd hg
  have h (l : ℝ) (hl : 0<l) :
      0<staticDensity S.dynamics x a b (l+t) ∧
      staticDensity S.dynamics x a b (l+t)<staticDensity S.dynamics (x+t) a b l ∧
      staticDensity S.dynamics (x+t) a b l<staticDensity S.dynamics x a b l := by
    rw [staticDensity_eq_literal_g S x a b (l+t) hx ha.le hb.le (add_nonneg hl.le ht.le),
      staticDensity_eq_literal_g S (x+t) a b l (by linarith) ha.le hb.le hl.le,
      staticDensity_eq_literal_g S x a b l hx ha.le hb.le hl.le]
    exact literal_pole_compliance_integrand_order S hspread x a b l t hx ha hb hl.le ht
  have hL : ∀ᵐ l ∂μ, l∈Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  refine ⟨?_,?_,?_⟩
  · have hpos := integral_lt_of_everywhere_ae_lt μ (show Integrable (fun _ : ℝ=>(0:ℝ)) μ from integrable_zero ℝ ℝ μ) hA hμ
      (hL.mono (fun l hl=>(h l hl).1))
    simpa only [poleTail,integral_zero] using hpos
  · exact integral_lt_of_everywhere_ae_lt μ hA hB hμ (hL.mono (fun l hl=>(h l hl).2.1))
  · simpa only [compTail,add_zero] using
      integral_lt_of_everywhere_ae_lt μ hB hC hμ (hL.mono (fun l hl=>(h l hl).2.2))

def poleKernelOriginal (S : SpectralPort ι) (M x a b z : ℝ) :=
  (M/(32*Real.pi^2))*z*∫ u, poleTail S x a b (parameterFraction u*z) ∂parameterMeasure

def compKernelOriginal (S : SpectralPort ι) (M x a b z : ℝ) :=
  (M/(32*Real.pi^2))*z*∫ u, compTail S x a b (parameterFraction u*z) ∂parameterMeasure

omit [DecidableEq ι] in
theorem original_spacelike_strict_order (S : SpectralPort ι) (hspread : baseVisibleSpread S)
    (M x a b δ z : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hz : 0<z) (hg : ∀ i, δ≤S.mass i^2) :
    0<poleKernelOriginal S M x a b z ∧
    poleKernelOriginal S M x a b z<compKernelOriginal S M x a b z ∧
    compKernelOriginal S M x a b z<(M/(32*Real.pi^2))*z*compTail S x a b 0 := by
  have hP : IsProbabilityMeasure parameterMeasure := parameter_probability
  let A := fun u=>poleTail S x a b (parameterFraction u*z)
  let B := fun u=>compTail S x a b (parameterFraction u*z)
  let C := compTail S x a b 0
  have haM : Measurable A := by
    let f := fun p : ℝ×ℝ=>staticDensity S.dynamics x a b (p.2+parameterFraction p.1*z)
    have hf : Measurable f := by
      unfold f staticDensity parameterFraction
      simp only [S.dynamics_T]
      unfold SpectralPort.T SpectralPort.alpha SpectralPort.beta
      fun_prop
    exact hf.stronglyMeasurable.integral_prod_right'.measurable
  have hbM : Measurable B := by
    let f := fun p : ℝ×ℝ=>staticDensity S.dynamics (x+parameterFraction p.1*z) a b p.2
    have hf : Measurable f := by
      unfold f staticDensity parameterFraction
      simp only [S.dynamics_T]
      unfold SpectralPort.T SpectralPort.alpha SpectralPort.beta
      fun_prop
    exact hf.stronglyMeasurable.integral_prod_right'.measurable
  have hAE : ∀ᵐ u ∂parameterMeasure, 0<A u ∧ A u<B u ∧ B u<C := by
    filter_upwards [parameter_ae] with u hu
    exact direct_tail_order S hspread x a b δ (parameterFraction u*z) hx ha hb hd
      (mul_pos (mul_pos hu.1 (sub_pos.mpr hu.2)) hz) hg
  have hAi : Integrable A parameterMeasure := by
    refine (integrable_const C).mono' haM.aestronglyMeasurable ?_
    exact hAE.mono (fun u h=>by rw [Real.norm_of_nonneg h.1.le]; exact (h.2.1.trans h.2.2).le)
  have hBi : Integrable B parameterMeasure := by
    refine (integrable_const C).mono' hbM.aestronglyMeasurable ?_
    exact hAE.mono (fun u h=>by rw [Real.norm_of_nonneg (h.1.trans h.2.1).le]; exact h.2.2.le)
  have hn : parameterMeasure univ≠0 := by simp
  have h0 := integral_lt_of_everywhere_ae_lt parameterMeasure (show Integrable (fun _ : ℝ=>(0:ℝ)) parameterMeasure from integrable_zero ℝ ℝ parameterMeasure)
    hAi hn (hAE.mono (fun u h=>h.1))
  have h1 := integral_lt_of_everywhere_ae_lt parameterMeasure hAi hBi hn (hAE.mono (fun u h=>h.2.1))
  have h2 := integral_lt_of_everywhere_ae_lt parameterMeasure hBi (integrable_const C) hn
    (hAE.mono (fun u h=>h.2.2))
  have hPref : 0<(M/(32*Real.pi^2))*z := by positivity
  refine ⟨mul_pos hPref ?_,mul_lt_mul_of_pos_left h1 hPref,mul_lt_mul_of_pos_left ?_ hPref⟩
  · simpa only [integral_zero] using h0
  · simpa only [integral_const,probReal_univ,one_smul] using h2

omit [DecidableEq ι] in
theorem inverse_port_one_visible_gap (S : SpectralPort ι) (m₀ l : ℝ)
    (hs : ∀ i, S.w i ≠ 0 → S.mass i^2=m₀) :
    inversePort S l=l+m₀ := by
  have h : moment S 1 l=(l+m₀)⁻¹ := by
    unfold moment
    simp only [pow_one]
    have hEq : (∑ i, S.w i*inverseGap S i l)=∑ i, S.w i*(l+m₀)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h0 : S.w i=0
      · simp [h0]
      · simp only [inverseGap,hs i h0]
    rw [hEq,← Finset.sum_mul,S.w_unit,one_mul]
  rw [inversePort,h,inv_inv]

omit [DecidableEq ι] in
theorem one_visible_gap_euclidean_equal (S : SpectralPort ι) (M x a b z m₀ : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hz : 0≤z)
    (hs : ∀ i, S.w i ≠ 0 → S.mass i^2=m₀) :
    poleKernelOriginal S M x a b z=compKernelOriginal S M x a b z := by
  have H (t : ℝ) (ht : 0≤t) : poleTail S x a b t=compTail S x a b t := by
    unfold poleTail compTail
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with l hl
    rw [staticDensity_eq_literal_g S x a b (l+t) hx ha hb (add_nonneg (mem_Ioi.1 hl).le ht),
      staticDensity_eq_literal_g S (x+t) a b l (add_nonneg hx ht) ha hb (mem_Ioi.1 hl).le,
      inverse_port_one_visible_gap S m₀ (l+t) hs,inverse_port_one_visible_gap S m₀ l hs]
    congr 1
    ring
  unfold poleKernelOriginal compKernelOriginal
  congr 1
  apply integral_congr_ae
  filter_upwards [parameter_ae] with u hu
  exact H _ (mul_nonneg (mul_pos hu.1 (sub_pos.mpr hu.2)).le hz)

omit [DecidableEq ι] in
theorem original_pole_displacement_larger_at_fixed_load (S : SpectralPort ι)
    (hspread : baseVisibleSpread S) (M x a b δ z τ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ) (hz : 0<z)
    (hτ : 0<τ) (hg : ∀ i, δ≤S.mass i^2) :
    τ/compKernelOriginal S M x a b z<τ/poleKernelOriginal S M x a b z := by
  obtain ⟨hp,hpC,_⟩ := original_spacelike_strict_order S hspread M x a b δ z hM hx ha hb hd hz hg
  exact div_lt_div_of_pos_left hτ hp hpC

#print axioms literal_pole_tail_equals_common_shift
#print axioms direct_tail_order
#print axioms original_spacelike_strict_order
#print axioms one_visible_gap_euclidean_equal
#print axioms original_pole_displacement_larger_at_fixed_load
end
end SAQG.Full.Dynamics.Section16IntegratedOrder
