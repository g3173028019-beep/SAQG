import Quantum.Section05MeasuredSchur
import Quantum.Section05ExposureComparison
import Quantum.AnalyticBridge

/-! §5.5 org:comparison on the actual measured finite first-order body.
The same complete exposure yields the strictly suppressed F, J and |F'|.
The line Euler coefficient is computed separately at zero frequency. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval
namespace SAQG.Quantum.Section05
open SAQG.Full.Dynamics
set_option maxHeartbeats 900000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem measured_T_measurable (S : SpectralPort ι) : Measurable S.T := by
  unfold SpectralPort.T SpectralPort.alpha SpectralPort.beta
  fun_prop

private theorem exposure2_ae (a b : ℝ) :
    ∀ᵐ r ∂exposureMeasure a b, r.1∈Ioc 0 a ∧ r.2∈Ioc 0 b := by
  unfold exposureMeasure
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)

private theorem fixed_exposure_log (f x a b : ℝ) (hf : 0<f) (hp : 0<f+x)
    (ha : 0≤a) (hb : 0≤b) :
    (∫ r : ℝ×ℝ, (f+x+r.1+r.2)⁻¹^2 ∂exposureMeasure a b)
      = Real.log (mixedRatio f⁻¹ x a b) := by
  let F := fun r : ℝ×ℝ=>(f+x+r.1+r.2)⁻¹^2
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  have H : Integrable F (exposureMeasure a b) := by
    refine (integrable_const ((f+x)⁻¹^2 : ℝ)).mono' (by unfold F; fun_prop) ?_
    filter_upwards [exposure2_ae a b] with r hr
    have h : f+x≤f+x+r.1+r.2 := by linarith [hr.1.1,hr.2.1]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hp.trans_le h).le) (inv_anti₀ hp h) 2
  change (∫ r,F r ∂exposureMeasure a b)=_
  unfold exposureMeasure at *
  rw [integral_prod _ H]
  simp_rw [← intervalIntegral.integral_of_le ha,← intervalIntegral.integral_of_le hb]
  dsimp only [F]
  simp only [inv_pow]
  rw [rectangular_load_log (f+x) a b hp ha hb]
  congr 1
  unfold mixedRatio
  have hpa : 0<f+x+a := by linarith
  have hpb : 0<f+x+b := by linarith
  have hpab : 0<f+x+a+b := by linarith
  have Z (w : ℝ) : 1+w*f⁻¹=(f+w)*f⁻¹ := by field_simp [hf.ne']
  rw [Z (x+a),Z (x+b),Z x,Z (x+a+b)]
  have E : f+(x+a)=f+x+a := by ring
  have E' : f+(x+b)=f+x+b := by ring
  have E'' : f+(x+a+b)=f+x+a+b := by ring
  rw [E,E',E'']
  field_simp [hf.ne',hp.ne',hpab.ne']

/-- This is the literal log determinant integral, on an open gapped
offset domain (which also gives an ordinary derivative at physical x=0). -/
theorem physical_log_is_exposure (f : ℝ→ℝ) (hf : Measurable f) (a b y x : ℝ)
    (hy : 0<y) (hxy : 0<y+x) (ha : 0≤a) (hb : 0≤b) (hl : ∀ l>0,l+y≤f l) :
    (∫ l in Ioi (0:ℝ),Real.log (mixedRatio (f l)⁻¹ x a b))=exposureMoment f 2 x a b := by
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  have H := exposure_moment_integrable f hf a b y x hxy 2 (by decide) hl
  unfold exposureMoment
  change _=∫ q,exposureMomentKernel f 2 x q ∂(exposureMeasure a b).prod (volume.restrict (Ioi 0))
  rw [integral_prod_symm _ H]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with l hL
  have hL' : 0<l := hL
  have hp := hl l hL'
  exact (fixed_exposure_log (f l) x a b (by linarith) (by linarith) ha hb).symm

/-- Real measured original I_H and rigid response at the *matched*
compliance, including strict suppression of the ordinary derivative. -/
theorem actual_static_matching_calibration (m : ℝ) (g : ι→ℝ) (L : Matrix ι ι ℝ)
    (PL : L.PosDef) (PH : (contactBody m g L).PosDef) (hg : g≠0)
    (hbar M a b x : ℝ) (hh : 0<hbar) (hM : 0<M) (ha : 0<a) (hb : 0<b) (hx : 0≤x) :
    let S := SpectralPort.fromSupport (contactBody m g L) PH (sourceContactColumn ι)
      (source_contact_column_unit (ι:=ι))
    let y := contactStaticMass m g L^2
    let I := fun t=>S.mixedWork t a b
    let I₀ := fun t=>∫ l in Ioi (0:ℝ),Real.log (mixedRatio (l+y)⁻¹ t a b)
    let F := fun t=> (M*hbar/(32*Real.pi^2))*I t
    let F₀ := fun t=> (M*hbar/(32*Real.pi^2))*I₀ t
    let J := fun t=> (hbar/(8*Real.pi))*I t
    let J₀ := fun t=> (hbar/(8*Real.pi))*I₀ t
    S.T 0=y⁻¹ ∧
      HasDerivAt F (-(M*hbar/(16*Real.pi^2))*exposureMoment (fun l=>(S.T l)⁻¹) 3 x a b) x ∧
      HasDerivAt F₀ (-(M*hbar/(16*Real.pi^2))*exposureMoment (fun l=>l+y) 3 x a b) x ∧
      0<F x ∧ F x<F₀ x ∧ 0<J x ∧ J x<J₀ x ∧ 0 < |deriv F x| ∧ |deriv F x| < |deriv F₀ x| := by
  intro S y I I₀ F F₀ J J₀
  let f := fun l=>(S.T l)⁻¹
  let f₀ := fun l : ℝ=>l+y
  let K := M*hbar/(32*Real.pi^2)
  have Kpos : 0<K := by dsimp [K]; positivity
  have Jpos : 0<hbar/(8*Real.pi) := by positivity
  have H := actual_block_measured_static_strict m g L PL PH
  have hy : 0<y := sq_pos_of_pos (actual_contact_static_mass_positive m g L PL PH)
  have hxy : 0<y+x := by linarith
  have hf : Measurable f := (measured_T_measurable S).inv
  have hf₀ : Measurable f₀ := by dsimp [f₀]; fun_prop
  have G (l : ℝ) (hl : 0<l) : l+y < f l := by
    have Q := H.2 l hl hg
    change y+l<f l at Q
    linarith
  have Hf (t : ℝ) (ht : -y<t) : I t=exposureMoment f 2 t a b := by
    have Q := physical_log_is_exposure f hf a b y t hy (by linarith) ha.le hb.le
      (fun l hl=>(G l hl).le)
    simpa only [f,inv_inv,I,SpectralPort.mixedWork] using Q
  have Hf₀ (t : ℝ) (ht : -y<t) : I₀ t=exposureMoment f₀ 2 t a b :=
    physical_log_is_exposure f₀ hf₀ a b y t hy (by linarith) ha.le hb.le (fun _ _=>le_rfl)
  have N : Ioi (-y)∈𝓝 x := Ioi_mem_nhds (by linarith)
  have HI : HasDerivAt I (-2*exposureMoment f 3 x a b) x := by
    apply (physical_exposure_derivative f hf a b y x hxy (fun l hl=>(G l hl).le)).congr_of_eventuallyEq
    filter_upwards [N] with t ht
    exact Hf t ht
  have HI₀ : HasDerivAt I₀ (-2*exposureMoment f₀ 3 x a b) x := by
    apply (physical_exposure_derivative f₀ hf₀ a b y x hxy (fun _ _=>le_rfl)).congr_of_eventuallyEq
    filter_upwards [N] with t ht
    exact Hf₀ t ht
  have pI := physical_exposure_moment_strict f hf a b y x ha hb hxy 2 (by decide) G
  have pD := physical_exposure_moment_strict f hf a b y x ha hb hxy 3 (by decide) G
  have pI' : 0<I x ∧ I x<I₀ x := by
    rw [Hf x (by linarith),Hf₀ x (by linarith)]
    exact pI
  have E (r : ℝ) : K*(-2*r)=-(M*hbar/(16*Real.pi^2))*r := by
    unfold K
    ring
  have DF := HI.const_mul K
  have DF₀ := HI₀.const_mul K
  rw [E] at DF DF₀
  have hfac : 0<M*hbar/(16*Real.pi^2) := by positivity
  refine ⟨H.1,DF,DF₀,mul_pos Kpos pI'.1,mul_lt_mul_of_pos_left pI'.2 Kpos,
    mul_pos Jpos pI'.1,mul_lt_mul_of_pos_left pI'.2 Jpos,?_,?_⟩
  · rw [DF.deriv,neg_mul,abs_neg,abs_of_pos (mul_pos hfac pD.1)]
    exact mul_pos hfac pD.1
  · rw [DF.deriv,DF₀.deriv,neg_mul,neg_mul,abs_neg,abs_neg,
      abs_of_pos (mul_pos hfac pD.1),abs_of_pos (mul_pos hfac (pD.1.trans pD.2))]
    exact mul_lt_mul_of_pos_left pD.2 hfac

/-- Per-copy normal guide Euler derivative, keeping the original four
station weights rather than reusing the off-zero-frequency work. -/
def actualGuideLineEuler (hbar T a b x : ℝ) : ℝ :=
  -(hbar/(8*Real.pi))*(
    (1/12)*Real.log (1+x*T)+(1/6)*Real.log (1+(x+a)*T)+
    (1/6)*Real.log (1+(x+b)*T)+(1/12)*Real.log (1+(x+a+b)*T))

theorem matched_static_euler_exact (hbar y a b x : ℝ) (hy : 0<y) (hx : 0≤x)
    (ha : 0≤a) (hb : 0≤b) :
    HasDerivAt (actualGuideLineEuler hbar y⁻¹ a b)
      (lineEulerDerivative hbar y {x:=x,a:=a,b:=b}) x := by
  have h (c : ℝ) (hc : 0≤c) :
      HasDerivAt (fun t=>Real.log (1+(t+c)*y⁻¹)) (y+x+c)⁻¹ x := by
    have hE : 1+(x+c)*y⁻¹=(y+x+c)*y⁻¹ := by field_simp [hy.ne']; ring
    have hn : 1+(x+c)*y⁻¹≠0 := by positivity
    have Q := (((hasDerivAt_id x).add_const c).mul_const y⁻¹).const_add 1
    convert Q.log hn using 1
    · funext t
      rfl
    · simp only [one_mul,id_eq]
      change (y+x+c)⁻¹ = y⁻¹/(1+(x+c)*y⁻¹)
      rw [hE]
      field_simp [hy.ne', (by linarith : 0<y+x+c).ne']
  have H := ((((h 0 (by norm_num)).const_mul (1/12)).add ((h a ha).const_mul (1/6))).add
    ((h b hb).const_mul (1/6))).add ((h (a+b) (by positivity)).const_mul (1/12))
  convert H.const_mul (-(hbar/(8*Real.pi))) using 1
  · ext s
    simp only [actualGuideLineEuler, Pi.add_apply, add_zero, add_assoc]
  · simp only [lineEulerDerivative, add_zero, div_eq_mul_inv]
    ring

#print axioms physical_log_is_exposure
#print axioms actual_static_matching_calibration
#print axioms matched_static_euler_exact
end SAQG.Quantum.Section05
