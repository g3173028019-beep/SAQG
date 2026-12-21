import Dynamics.Analytic
import Quantum.ResponseCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Gaussian §5: the literal two-load and frequency measure. The lower
gap is used only as a majorant, not substituted for the moving response. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval
namespace SAQG.Quantum.Section05
open SAQG.Full.Dynamics
set_option maxHeartbeats 900000

abbrev Exposure3 := (ℝ×ℝ)×ℝ

def physicalExposure (a b : ℝ) : Measure Exposure3 :=
  (exposureMeasure a b).prod (volume.restrict (Ioi (0:ℝ)))

def exposureMomentKernel (f : ℝ→ℝ) (n : ℕ) (x : ℝ) (q : Exposure3) : ℝ :=
  (f q.2+x+q.1.1+q.1.2)⁻¹^n

def exposureMoment (f : ℝ→ℝ) (n : ℕ) (x a b : ℝ) : ℝ :=
  ∫ q, exposureMomentKernel f n x q ∂physicalExposure a b

private theorem exposure_ae (a b : ℝ) :
    ∀ᵐ q ∂physicalExposure a b, q.1.1∈Ioc 0 a ∧ q.1.2∈Ioc 0 b ∧ q.2∈Ioi 0 := by
  have hu : ∀ᵐ r ∂exposureMeasure a b, r.1∈Ioc 0 a ∧ r.2∈Ioc 0 b := by
    unfold exposureMeasure
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hs : MeasurableSet {q : Exposure3 | q.1.1∈Ioc 0 a ∧ q.1.2∈Ioc 0 b ∧ q.2∈Ioi 0} := by
    have A : MeasurableSet ((fun q : Exposure3=>q.1.1) ⁻¹' Ioc (0:ℝ) a) :=
      measurableSet_Ioc.preimage (by fun_prop)
    have B : MeasurableSet ((fun q : Exposure3=>q.1.2) ⁻¹' Ioc (0:ℝ) b) :=
      measurableSet_Ioc.preimage (by fun_prop)
    have C : MeasurableSet ((fun q : Exposure3=>q.2) ⁻¹' Ioi (0:ℝ)) :=
      measurableSet_Ioi.preimage measurable_snd
    exact A.inter (B.inter C)
  exact (Measure.ae_prod_iff_ae_ae hs (μ:=exposureMeasure a b)
    (ν:=volume.restrict (Ioi (0:ℝ)))).2 (by
      filter_upwards [hu] with r hr
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with l hl
      exact ⟨hr.1,hr.2,hl⟩)

private theorem exposure_univ_pos (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    0<physicalExposure a b univ := by
  unfold physicalExposure exposureMeasure
  rw [← univ_prod_univ,Measure.prod_prod,← univ_prod_univ,Measure.prod_prod]
  simp only [Measure.restrict_apply_univ, Real.volume_Ioc, Real.volume_Ioi, sub_zero]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr ha).ne' (ENNReal.ofReal_pos.mpr hb).ne') ENNReal.top_ne_zero)

private theorem positive_tail_integrable (n : ℕ) (hn : 2≤n) (d : ℝ) (hd : 0<d) :
    IntegrableOn (fun l : ℝ => (l+d)⁻¹^n) (Ioi 0) := by
  let f := fun l : ℝ => l⁻¹^n
  have hN : -(n:ℝ)< -1 := by exact_mod_cast (show -(n:ℤ)< -1 by omega)
  have hm : (fun t : ℝ => t+d) '' Ioi 0=Ioi d := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      change d<x+d
      linarith [show 0<x from hx]
    · intro ht
      exact ⟨t-d,by change 0<t-d; linarith [show d<t from ht],by ring⟩
  have hF := (integrableOn_Ioi_rpow_of_lt (a:=(-(n:ℝ))) hN hd).congr_fun
    (g:=f) (fun t ht => by
      change t ^ (-(n:ℝ)) = t⁻¹ ^ n
      rw [Real.rpow_neg (by linarith [show d<t from ht]),Real.rpow_natCast,inv_pow])
    measurableSet_Ioi
  have hD : ∀ t∈Ioi (0:ℝ), HasDerivWithinAt (fun t : ℝ => t+d) (1:ℝ) (Ioi 0) t :=
    fun t _=>by simpa using ((hasDerivAt_id t).add_const d).hasDerivWithinAt
  have hI := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hD
    (add_left_injective d).injOn f).1 (hm.symm ▸ hF)
  simpa [f] using hI

private theorem typed_majorant (a b d : ℝ) (hd : 0<d) (n : ℕ) (hn : 2≤n) :
    Integrable (fun q : Exposure3 => (q.2+d)⁻¹^n) (physicalExposure a b) := by
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  have H : Integrable (fun _ : ℝ×ℝ => (1:ℝ)) (exposureMeasure a b) := integrable_const _
  unfold physicalExposure
  simpa only [one_mul] using H.mul_prod (positive_tail_integrable n hn d hd)

private theorem exposure_kernel_measurable (f : ℝ→ℝ) (hf : Measurable f) (n : ℕ) (x : ℝ) :
    Measurable (exposureMomentKernel f n x) := by
  unfold exposureMomentKernel
  fun_prop

private theorem exposure_kernel_lower (f : ℝ→ℝ) (n : ℕ) (x : ℝ) (q : Exposure3)
    (h : 0<f q.2+x+q.1.1+q.1.2) : 0<exposureMomentKernel f n x q :=
  pow_pos (inv_pos.mpr h) _

theorem exposure_moment_integrable (f : ℝ→ℝ) (hf : Measurable f)
    (a b y x : ℝ) (hxy : 0<y+x) (n : ℕ) (hn : 2≤n)
    (hl : ∀ l>0,l+y≤f l) :
    Integrable (exposureMomentKernel f n x) (physicalExposure a b) := by
  refine (typed_majorant a b (y+x) hxy n hn).mono'
    (exposure_kernel_measurable f hf n x).aestronglyMeasurable ?_
  filter_upwards [exposure_ae a b] with q hq
  have hp := hl q.2 hq.2.2
  have hb : q.2+(y+x)≤f q.2+x+q.1.1+q.1.2 := by
    linarith [hq.1.1,hq.2.1.1]
  have h : 0<q.2+(y+x) := by linarith [show 0<q.2 from hq.2.2]
  rw [Real.norm_eq_abs,abs_of_pos (exposure_kernel_lower f n x q (h.trans_le hb))]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (h.trans_le hb).le) (inv_anti₀ h hb) n

/-- If the measured reciprocal is strictly above its static-matched rigid
line at every positive frequency, every literal rectangular moment is
strictly smaller, not just its value at a selected load. -/
theorem physical_exposure_moment_strict (f : ℝ→ℝ) (hf : Measurable f)
    (a b y x : ℝ) (ha : 0<a) (hb : 0<b) (hxy : 0<y+x)
    (n : ℕ) (hn : 2≤n) (hl : ∀ l>0,l+y<f l) :
    0<exposureMoment f n x a b ∧
      exposureMoment f n x a b<exposureMoment (fun l=>l+y) n x a b := by
  let μ := physicalExposure a b
  let F := exposureMomentKernel f n x
  let G := exposureMomentKernel (fun l=>l+y) n x
  have hFi : Integrable F μ := exposure_moment_integrable f hf a b y x hxy n hn
    (fun l h=> (hl l h).le)
  have hGi : Integrable G μ := exposure_moment_integrable (fun l=>l+y) (by fun_prop)
    a b y x hxy n hn (fun _ _=>le_rfl)
  have hP : ∀ᵐ q ∂μ, 0<F q ∧ F q<G q := by
    filter_upwards [exposure_ae a b] with q hq
    have h0 : 0<q.2+y+(x+q.1.1+q.1.2) := by
      linarith [show 0<q.2 from hq.2.2, hq.1.1,hq.2.1.1]
    have h1 := hl q.2 hq.2.2
    constructor
    · exact exposure_kernel_lower f n x q (by linarith)
    · have H := inverse_gap_kernel_decreases (q.2+y) (f q.2) (x+q.1.1+q.1.2)
        n (by omega) h0 h1
      simpa only [F,G,exposureMomentKernel,← add_assoc] using H
  have hμ : 0<μ univ := exposure_univ_pos a b ha hb
  have positive (V : Exposure3→ℝ) (hV : Integrable V μ) (hVP : ∀ᵐ q ∂μ, 0<V q) :
      0<∫ q,V q ∂μ := by
    have S : Function.support V =ᵐ[μ] (univ : Set Exposure3) :=
      hVP.mono fun q hq=>by simp [Function.mem_support,hq.ne']
    exact (integral_pos_iff_support_of_nonneg_ae (hVP.mono fun _ hq=>hq.le) hV).2
      (by rw [measure_congr S]; exact hμ)
  constructor
  · exact positive F hFi (hP.mono fun _ hq=>hq.1)
  · have H := positive (G-F) (hGi.sub hFi) (hP.mono fun q hq=>show 0<G q-F q from sub_pos.mpr hq.2)
    simp only [Pi.sub_apply,integral_sub hGi hFi] at H
    exact sub_pos.mp H

/-- Ordinary derivative on the actual open gapped neighborhood, including
at a nonnegative physical offset x=0. The cube has the same measure. -/
theorem physical_exposure_derivative (f : ℝ→ℝ) (hf : Measurable f)
    (a b y x : ℝ) (hxy : 0<y+x) (hl : ∀ l>0,l+y≤f l) :
    HasDerivAt (fun t=>exposureMoment f 2 t a b) (-2*exposureMoment f 3 x a b) x := by
  let μ := physicalExposure a b
  let d := (y+x)/2
  have hd : 0<d := by dsimp [d]; positivity
  let U := Ioi (x-d)
  have hU : U∈𝓝 x := Ioi_mem_nhds (by linarith)
  let F : ℝ→Exposure3→ℝ := fun t=>exposureMomentKernel f 2 t
  let D : ℝ→Exposure3→ℝ := fun t q=> -2*exposureMomentKernel f 3 t q
  have hF (t : ℝ) : Measurable (F t) := exposure_kernel_measurable f hf 2 t
  have hD (t : ℝ) : Measurable (D t) := measurable_const.mul (exposure_kernel_measurable f hf 3 t)
  have B (q : Exposure3) (hq : q.1.1∈Ioc 0 a ∧ q.1.2∈Ioc 0 b ∧ q.2∈Ioi 0)
      (t : ℝ) (ht : t∈U) : q.2+d≤f q.2+t+q.1.1+q.1.2 := by
    have H := hl q.2 hq.2.2
    change x-d<t at ht
    dsimp [d] at *
    linarith [hq.1.1,hq.2.1.1]
  have Bd : ∀ᵐ q ∂μ, ∀ t∈U, ‖D t q‖≤2*(q.2+d)⁻¹^3 := by
    filter_upwards [exposure_ae a b] with q hq
    intro t ht
    have hB := B q hq t ht
    have hq' : 0<q.2+d := by linarith [show 0<q.2 from hq.2.2]
    have hp := exposure_kernel_lower f 3 t q (hq'.trans_le hB)
    dsimp only [D]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp,abs_neg,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr (hq'.trans_le hB).le) (inv_anti₀ hq' hB) 3)
      (by norm_num)
  have Hder : ∀ᵐ q ∂μ, ∀ t∈U, HasDerivAt (F · q) (D t q) t := by
    filter_upwards [exposure_ae a b] with q hq
    intro t ht
    have hq' : 0<q.2+d := by linarith [show 0<q.2 from hq.2.2]
    have hp := hq'.trans_le (B q hq t ht)
    have HA := ((((hasDerivAt_const t (f q.2)).add (hasDerivAt_id t)).add_const q.1.1).add_const q.1.2)
    have E : HasDerivAt (fun s=>f q.2+s+q.1.1+q.1.2) 1 t := by simpa using HA
    convert (E.inv hp.ne').pow 2 using 1
    all_goals try rfl
    change -2*(f q.2+t+q.1.1+q.1.2)⁻¹^3 =
      2*(f q.2+t+q.1.1+q.1.2)⁻¹^1*(-1/(f q.2+t+q.1.1+q.1.2)^2)
    field_simp [hp.ne']
  have HI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=D)
    (bound:=fun q=>2*(q.2+d)⁻¹^3) hU
    (.of_forall fun t=>(hF t).aestronglyMeasurable)
    (exposure_moment_integrable f hf a b y x hxy 2 (by decide) hl) (hD x).aestronglyMeasurable
    Bd ((typed_majorant a b d hd 3 (by decide)).const_mul 2) Hder).2
  unfold D at HI
  rw [integral_const_mul] at HI
  exact HI

#print axioms exposure_moment_integrable
#print axioms physical_exposure_moment_strict
#print axioms physical_exposure_derivative
end SAQG.Quantum.Section05
