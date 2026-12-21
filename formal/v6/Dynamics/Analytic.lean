import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Dynamics.Spectral

/-!
Long-guide zero-frequency calibration for the *same* moving port:
dressed:target, rev:pair, post:mass, exact source 45f0de419440aa86d08b2ddceabcf7a812ec4e9f.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology
namespace SAQG.Full.Dynamics

private theorem invSquare_interval (m b : ℝ) (hm : 0 < m) (hb : 0 ≤ b) :
    (∫ v in 0..b, ((m+v)^2)⁻¹) = m⁻¹-(m+b)⁻¹ := by
  have nz : ∀ v ∈ uIcc (0:ℝ) b, m+v ≠ 0 := by
    intro v hv
    rw [uIcc_of_le hb] at hv
    linarith [hv.1]
  have hd : ∀ v ∈ uIcc (0:ℝ) b, HasDerivAt
      (fun t : ℝ => -(m+t)⁻¹) (((m+v)^2)⁻¹) v := by
    intro v hv
    have H := ((hasDerivAt_const v m).add (hasDerivAt_id v)).inv (nz v hv)
    convert H.neg using 1
    all_goals try rfl
    simp [neg_div,one_div]
  have hI : IntervalIntegrable (fun v : ℝ => ((m+v)^2)⁻¹) volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_const.add continuous_id.continuousOn).pow 2 |>.inv₀
      (fun v hv => pow_ne_zero 2 (nz v hv))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI]
  ring_nf

private theorem inv_interval (m b : ℝ) (hm : 0 < m) (hb : 0 ≤ b) :
    (∫ v in 0..b, (m+v)⁻¹) = Real.log (m+b)-Real.log m := by
  have nz : ∀ v ∈ uIcc (0:ℝ) b, m+v ≠ 0 := by
    intro v hv
    rw [uIcc_of_le hb] at hv
    linarith [hv.1]
  have hd : ∀ v ∈ uIcc (0:ℝ) b, HasDerivAt
      (fun t : ℝ => Real.log (m+t)) ((m+v)⁻¹) v := by
    intro v hv
    simpa [Function.comp_def] using ((Real.hasDerivAt_log (nz v hv)).comp v
      ((hasDerivAt_const v m).add (hasDerivAt_id v)))
  have hI : IntervalIntegrable (fun v : ℝ => (m+v)⁻¹) volume 0 b :=
    ((continuousOn_const.add continuous_id.continuousOn).inv₀ nz).intervalIntegrable
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI

/-- Both exposure integrals are performed, not inserted as the claimed
four-log identity. The parameter m is f(λ)+x on the gapped branch. -/
theorem rectangular_load_log (m a b : ℝ) (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ u in 0..a, ∫ v in 0..b, ((m+u+v)^2)⁻¹) =
      Real.log (((m+a)*(m+b))/(m*(m+a+b))) := by
  have A : IntervalIntegrable (fun u : ℝ => (m+u)⁻¹) volume 0 a := by
    refine ((continuousOn_const.add continuous_id.continuousOn).inv₀ ?_).intervalIntegrable
    intro u hu; rw [uIcc_of_le ha] at hu; change _ + u ≠ 0; linarith [hu.1]
  have B : IntervalIntegrable (fun u : ℝ => (m+b+u)⁻¹) volume 0 a := by
    refine ((continuousOn_const.add continuous_id.continuousOn).inv₀ ?_).intervalIntegrable
    intro u hu; rw [uIcc_of_le ha] at hu; change m+b+u ≠ 0; linarith [hu.1]
  calc
    _ = ∫ u in 0..a, (m+u)⁻¹-(m+b+u)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ha] at hu
      dsimp only
      rw [invSquare_interval _ _ (by linarith [hu.1]) hb]
      ring_nf
    _ = _ := by
      rw [intervalIntegral.integral_sub A B,inv_interval m a hm ha,
        inv_interval (m+b) a (by linarith) ha]
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      ring_nf

/-- Exact measured ratio in post:mass, using the same first-order T as
rev:column. No small-load expansion has been made. -/
def staticDensity (P : Support ℝ) (x a b L : ℝ) : ℝ :=
  let T := portResponse P L
  Real.log (((1+(x+a)*T)*(1+(x+b)*T))/((1+x*T)*(1+(x+a+b)*T)))

/-- Exposures and log determinant use a single port, rigorously linked. -/
theorem pointwise_calibration (P : Support ℝ) (x a b L delta : ℝ)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 0 ≤ x) (hL : 0 ≤ L)
    (hd : 0 < delta) (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    (∫ u in 0..a, ∫ v in 0..b, compressedPort P (x+u+v) L ^2) =
      staticDensity P x a b L := by
  let T := portResponse P L
  have hp : 0 < T := by
    have H := (compressedPort_bound P 0 L delta (by norm_num) hL hd hg).1
    simpa [compressedPort,T] using H
  have hi : 0 < T⁻¹ := inv_pos.mpr hp
  have hs : 0 < T⁻¹+x := by linarith
  change _ = Real.log (((1+(x+a)*T)*(1+(x+b)*T))/((1+x*T)*(1+(x+a+b)*T)))
  calc
    _ = ∫ u in 0..a, ∫ v in 0..b, (((T⁻¹+x)+u+v)^2)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro u hu
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le ha] at hu
      rw [uIcc_of_le hb] at hv
      dsimp only
      rw [compressedPort_inv P (x+u+v) L (by linarith [hu.1,hv.1]) hL]
      simp only [inv_pow]
      unfold T
      ring_nf
    _ = _ := by
      rw [rectangular_load_log _ _ _ hs ha hb]
      congr 1
      field_simp [show T ≠ 0 by positivity, show T⁻¹+x ≠ 0 by positivity,
        show T⁻¹+x+a+b ≠ 0 by positivity, show (1:ℝ)+x*T ≠ 0 by positivity,
        show (1:ℝ)+(x+a+b)*T ≠ 0 by positivity]
      ring


def magSq (q : ℝ × ℝ) : ℝ := q.1^2+q.2^2

/-- Verifies the angular and squared-radius substitutions, including the
factor π from the two-dimensional frequency plane. -/
theorem radial_square_integral (f : ℝ → ℝ) :
    (∫ q : ℝ × ℝ, f (magSq q)) =
      Real.pi*(∫ E in Ioi (0:ℝ), f E) := by
  rw [← integral_comp_polarCoord_symm]
  have tr (p : ℝ × ℝ) : magSq (polarCoord.symm p) = p.1^2 := by
    simp only [magSq,polarCoord_symm_apply]
    calc
      _ = p.1^2*(Real.sin p.2^2+Real.cos p.2^2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  simp_rw [tr, smul_eq_mul]
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 * f (p.1^2)) = _
  have eqv : (fun p : ℝ×ℝ => p.1*f (p.1^2)) =
      (fun p : ℝ×ℝ => (p.1*f (p.1^2))*(1:ℝ)) := by funext; ring
  rw [eqv, show (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (p.1 * f (p.1^2))*(1:ℝ)) =
      (∫ r in Ioi (0:ℝ), r*f (r^2))*(∫ _ in Ioo (-Real.pi) Real.pi, (1:ℝ)) from
    setIntegral_prod_mul (fun r : ℝ => r*f (r^2)) (fun _ : ℝ => (1:ℝ))
      (Ioi 0) (Ioo (-Real.pi) Real.pi)]
  have h := integral_comp_rpow_Ioi_of_pos (g:=f) (p:=2) (by norm_num)
  rw [show (2:ℝ)-1=1 by norm_num] at h
  simp only [Real.rpow_one, smul_eq_mul] at h
  have h2 : (∫ r in Ioi (0:ℝ), r*f (r^2))*(2:ℝ) = ∫ E in Ioi (0:ℝ), f E := by
    rw [← h, ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    change (r * f (r^2))*2 = (2*r)*f (r^2)
    rw [mul_comm (r*f (r^2)) 2, ← mul_assoc, Real.rpow_two]
  have ha : (∫ _ in Ioo (-Real.pi) Real.pi, (1:ℝ)) = 2*Real.pi := by
    simp only [integral_const, Measure.real_def, Measure.restrict_apply_univ,
      Real.volume_Ioo, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  rw [ha, ← h2]
  ring

theorem window_integrable (delta : ℝ) (hd : 0 < delta) :
    Integrable (fun q : ℝ×ℝ => (magSq q+delta)⁻¹^2) := by
  have hn : Real.sqrt delta ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hi : Integrable (fun t : ℝ => (delta+t^2)⁻¹) := by
    have H := (integrable_inv_one_add_mul_sq (inv_ne_zero hn)).const_mul delta⁻¹
    refine H.congr (Filter.Eventually.of_forall (fun t => ?_))
    have hs := Real.sq_sqrt hd.le
    dsimp only
    have hT : delta*(1+((Real.sqrt delta)⁻¹*t)^2)=delta+t^2 := by
      field_simp
      rw [hs]
    rw [← mul_inv, hT]
  let f : ℝ × ℝ → ℝ := fun q => (delta+q.1^2)⁻¹*(delta+q.2^2)⁻¹
  have hf : Integrable f := hi.mul_prod hi
  apply hf.mono' (by unfold magSq; fun_prop)
  filter_upwards with q
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  unfold f magSq
  have Hx : 0 < delta+q.1^2 := by positivity
  have Hy : 0 < delta+q.2^2 := by positivity
  rw [← mul_inv, inv_pow]
  apply inv_anti₀ (mul_pos Hx Hy)
  nlinarith [sq_nonneg q.1, sq_nonneg q.2, sq_nonneg (q.1^2), sq_nonneg (q.2^2),
    mul_nonneg hd.le (sq_nonneg q.1), mul_nonneg hd.le (sq_nonneg q.2),
    mul_nonneg (sq_nonneg q.1) (sq_nonneg q.2)]

abbrev PairVar := (ℝ × ℝ) × (ℝ × ℝ)

def exposureMeasure (a b : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0:ℝ) a)).prod (volume.restrict (Ioc (0:ℝ) b))

def responseMeasure (a b : ℝ) : Measure PairVar :=
  (exposureMeasure a b).prod volume

def pairBody (P : Support ℝ) (x p : ℝ) (q : PairVar) : ℝ :=
  let c := x+q.1.1+q.1.2
  let k := q.2
  compressedPort P c (magSq k) * compressedPort P c (magSq (k.1+p,k.2))

def pairIntegral (P : Support ℝ) (x a b p : ℝ) : ℝ :=
  ∫ q, pairBody P x p q ∂responseMeasure a b

private theorem total_measurable {A : Type*} [MeasurableSpace A] {S : Type*}
    (xs : List S) (f : S → A → ℝ) (hf : ∀ a ∈ xs, Measurable (f a)) :
    Measurable (fun t => total xs (fun a => f a t)) := by
  induction xs with
  | nil => exact measurable_const
  | cons a as ih =>
    exact (hf a (by simp)).add (ih (fun b hb => hf b (by simp [hb])))

private theorem total_continuousAt {A : Type*} [TopologicalSpace A] {S : Type*}
    (xs : List S) (f : S → A → ℝ) (t : A) (hf : ∀ a ∈ xs, ContinuousAt (f a) t) :
    ContinuousAt (fun t => total xs (fun a => f a t)) t := by
  induction xs with
  | nil => exact continuousAt_const
  | cons a as ih =>
    exact (hf a (by simp)).add (ih (fun b hb => hf b (by simp [hb])))

theorem measurable_compressed (P : Support ℝ) :
    Measurable (fun l : ℝ×ℝ => compressedPort P l.1 l.2) := by
  simp only [compressedPort, portResponse, alpha, beta]
  have ha := total_measurable P.levels (fun j (q : ℝ×ℝ) => alphaPart q.2 j)
    (fun j _ => by unfold alphaPart; fun_prop)
  have hb := total_measurable P.levels (fun j (q : ℝ×ℝ) => betaPart q.2 j)
    (fun j _ => by unfold betaPart; fun_prop)
  fun_prop

private theorem continuous_port (P : Support ℝ) (c L : ℝ)
    (hc : 0 ≤ c) (hL : 0 ≤ L) (delta : ℝ)
    (hd : 0 < delta) (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    ContinuousAt (fun l : ℝ×ℝ => compressedPort P l.1 l.2) (c,L) := by
  have ha := total_continuousAt P.levels (fun j (q : ℝ×ℝ) => alphaPart q.2 j) (c,L)
    (fun j hj => by
      unfold alphaPart
      change ContinuousAt (fun (l : ℝ×ℝ) => _ / (l.2+j.mass^2)) (c,L)
      apply continuousAt_const.div (continuous_snd.continuousAt.add continuousAt_const)
      change L+j.mass^2 ≠ 0
      linarith [hg j hj])
  have hb := total_continuousAt P.levels (fun j (q : ℝ×ℝ) => betaPart q.2 j) (c,L)
    (fun j hj => by
      unfold betaPart
      change ContinuousAt (fun (l : ℝ×ℝ) => _ / (l.2+j.mass^2)) (c,L)
      apply continuousAt_const.div (continuous_snd.continuousAt.add continuousAt_const)
      change L+j.mass^2 ≠ 0
      linarith [hg j hj])
  have h0 := (compressedPort_bound P 0 L delta (by norm_num) hL hd hg).1
  have hT : 0 < portResponse P L := by simpa [compressedPort] using h0
  have hden : 1+c*portResponse P L ≠ (0:ℝ) := (by positivity : 0 < 1+c*portResponse P L).ne'
  have ht : ContinuousAt (fun l : ℝ×ℝ => portResponse P l.2) (c,L) := by
    change ContinuousAt (fun l : ℝ×ℝ =>
      (total P.levels (alphaPart l.2))^2 + l.2*(total P.levels (betaPart l.2))^2) (c,L)
    exact (ha.pow 2).add (continuous_snd.continuousAt.mul (hb.pow 2))
  change ContinuousAt (fun l : ℝ×ℝ => portResponse P l.2/(1+l.1*portResponse P l.2)) (c,L)
  exact ht.div (continuousAt_const.add (continuous_fst.continuousAt.mul ht)) hden

theorem exposure_support_inner (a b : ℝ) :
    ∀ᵐ q ∂exposureMeasure a b, q.1 ∈ Ioc 0 a ∧ q.2 ∈ Ioc 0 b := by
  unfold exposureMeasure
  have hs : MeasurableSet (Ioc (0:ℝ) a ×ˢ Ioc (0:ℝ) b) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  rw [Measure.prod_restrict]
  exact ae_restrict_mem hs

theorem exposure_support (a b : ℝ) :
    ∀ᵐ q ∂responseMeasure a b, q.1.1 ∈ Ioc 0 a ∧ q.1.2 ∈ Ioc 0 b := by
  unfold responseMeasure
  have hs : MeasurableSet {q : PairVar | q.1.1 ∈ Ioc 0 a ∧ q.1.2 ∈ Ioc 0 b} :=
    (measurableSet_Ioc.prod measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) a ×ˢ Ioc (0:ℝ) b)).preimage measurable_fst
  refine (Measure.ae_prod_iff_ae_ae hs).2 ?_
  filter_upwards [exposure_support_inner a b] with q hq
  exact Filter.Eventually.of_forall (fun _ => hq)

/-- Uniform bound, actual integrability and dominated convergence for the
two-dimensional frequency integral across the same rectangular loads. -/
theorem pair_integral_continuousAt_zero (P : Support ℝ) (x a b delta : ℝ)
    (hx : 0 ≤ x) (hd : 0 < delta) (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    ContinuousAt (pairIntegral P x a b) 0 := by
  let C := 2+2/delta
  let w := fun q : PairVar => C * (magSq q.2 + delta)⁻¹^2
  have hcompact : IsFiniteMeasure (exposureMeasure a b) := by
    unfold exposureMeasure
    infer_instance
  have hb : Integrable w (responseMeasure a b) := by
    have H0 : Integrable (fun (_ : ℝ×ℝ) => C) (exposureMeasure a b) := integrable_const _
    exact H0.mul_prod (window_integrable _ hd)
  have hm := measurable_compressed P
  unfold ContinuousAt pairIntegral
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun p => pairBody P x p) (f:=pairBody P x 0) w ?_ ?_ hb ?_
  · exact Filter.Eventually.of_forall (fun p => (show Measurable (pairBody P x p) by
      unfold pairBody magSq
      fun_prop).aestronglyMeasurable)
  · filter_upwards [Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num)] with p hp
    filter_upwards [exposure_support a b] with q hq
    have hc : 0 ≤ x+q.1.1+q.1.2 := by linarith [hq.1.1,hq.2.1]
    have hp' : p^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp.2.le) (show 0 ≤ 1+p by linarith [hp.1])]
    have H := pair_domination P (x+q.1.1+q.1.2) q.2.1 q.2.2 p delta hc hp' hd hg
    change |compressedPort P (x+q.1.1+q.1.2) (q.2.1^2+q.2.2^2)*
      compressedPort P (x+q.1.1+q.1.2) ((q.2.1+p)^2+q.2.2^2)| ≤ w q
    rw [abs_of_nonneg H.1]
    exact H.2
  · filter_upwards [exposure_support a b] with q hq
    have hc : 0 ≤ x+q.1.1+q.1.2 := by linarith [hq.1.1,hq.2.1]
    have hL : 0 ≤ magSq q.2 := by unfold magSq; positivity
    let c := x+q.1.1+q.1.2
    have hcont := continuous_port P c (magSq q.2) hc hL delta hd hg
    have A : ContinuousAt (fun p : ℝ => (c,magSq (q.2.1+p,q.2.2))) 0 := by
      unfold magSq
      fun_prop
    have B : ContinuousAt (fun p : ℝ => compressedPort P c (magSq (q.2.1+p,q.2.2))) 0 := by
      have hcont' : ContinuousAt (fun l : ℝ×ℝ => compressedPort P l.1 l.2)
          ((fun r : ℝ => (c,magSq (q.2.1+r,q.2.2))) 0) := by simpa only [add_zero] using hcont
      have U := ContinuousAt.comp (g:=fun l : ℝ×ℝ => compressedPort P l.1 l.2)
        (f:=fun r : ℝ => (c,magSq (q.2.1+r,q.2.2))) (x:=(0:ℝ)) hcont' A
      simpa [Function.comp_def] using U
    change ContinuousAt (fun p : ℝ =>
      compressedPort P c (magSq q.2)*compressedPort P c (magSq (q.2.1+p,q.2.2))) 0
    exact continuousAt_const.mul B

def pairKernelZ (P : Support ℝ) (M x a b z : ℝ) : ℝ :=
  z*(M/(32*Real.pi^3))*pairIntegral P x a b (Real.sqrt z)

/-- The right derivative exists at z=0, with the actual unshifted
frequency integral as coefficient; this conclusion uses no infrared subtraction. -/
theorem pair_derivative_integral (P : Support ℝ) (M x a b delta : ℝ)
    (hx : 0 ≤ x) (hd : 0 < delta) (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    HasDerivWithinAt (pairKernelZ P M x a b) ((M/(32*Real.pi^3))*pairIntegral P x a b 0)
      (Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by norm_num : (0:ℝ) ∉ Ioi 0)]
  have HC : ContinuousAt (pairIntegral P x a b) (Real.sqrt (0:ℝ)) := by
    rw [Real.sqrt_zero]
    exact pair_integral_continuousAt_zero P x a b delta hx hd hg
  have C := HC.comp (Real.continuous_sqrt.continuousAt (x:=(0:ℝ)))
  have Cs : ContinuousAt (fun z : ℝ => pairIntegral P x a b (Real.sqrt z)) 0 :=
    C
  have H : ContinuousAt (fun z : ℝ => (M/(32*Real.pi^3))*pairIntegral P x a b (Real.sqrt z)) 0 :=
    continuousAt_const.mul Cs
  have Ht : Tendsto (fun z : ℝ => M/(32*Real.pi^3)*pairIntegral P x a b (Real.sqrt z))
      (𝓝[>] 0) (𝓝 (M/(32*Real.pi^3)*pairIntegral P x a b 0)) := by
    have HW := H.continuousWithinAt (s:=Ioi 0)
    change Tendsto _ (𝓝[>] 0)
      (𝓝 (M/(32*Real.pi^3)*pairIntegral P x a b (Real.sqrt 0))) at HW
    simpa only [Real.sqrt_zero] using HW
  apply Ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_field]
  unfold pairKernelZ
  simp only [zero_mul, sub_zero]
  rw [mul_assoc, mul_div_cancel_left₀ _ (ne_of_gt (show 0 < z from hz))]


theorem pair_integrable (P : Support ℝ) (x a b p delta : ℝ)
    (hx : 0 ≤ x) (hp : p^2 ≤ 1) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    Integrable (pairBody P x p) (responseMeasure a b) := by
  let C := 2+2/delta
  let w := fun q : PairVar => C * (magSq q.2 + delta)⁻¹^2
  have hcompact : IsFiniteMeasure (exposureMeasure a b) := by
    unfold exposureMeasure
    infer_instance
  have hb : Integrable w (responseMeasure a b) := by
    have H0 : Integrable (fun (_ : ℝ×ℝ) => C) (exposureMeasure a b) := integrable_const _
    exact H0.mul_prod (window_integrable _ hd)
  have hm := measurable_compressed P
  have hMeas : Measurable (pairBody P x p) := by unfold pairBody magSq; fun_prop
  refine hb.mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [exposure_support a b] with q hq
  have hc : 0 ≤ x+q.1.1+q.1.2 := by linarith [hq.1.1,hq.2.1]
  have H := pair_domination P (x+q.1.1+q.1.2) q.2.1 q.2.2 p delta hc hp hd hg
  change ‖compressedPort P (x+q.1.1+q.1.2) (q.2.1^2+q.2.2^2)*
    compressedPort P (x+q.1.1+q.1.2) ((q.2.1+p)^2+q.2.2^2)‖ ≤ w q
  rw [Real.norm_eq_abs,abs_of_nonneg H.1]
  exact H.2

/-- Fubini, not a reordering of conditionally convergent differences. -/
theorem pair_zero_static (P : Support ℝ) (x a b delta : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    pairIntegral P x a b 0 = Real.pi * (∫ L in Ioi (0:ℝ), staticDensity P x a b L) := by
  have H := pair_integrable P x a b 0 delta hx (by norm_num) hd hg
  unfold pairIntegral responseMeasure at *
  have hfin : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  rw [integral_prod_symm _ H]
  calc
    _ = ∫ q : ℝ×ℝ, staticDensity P x a b (magSq q) := by
      apply integral_congr_ae
      filter_upwards with q
      have hL : 0 ≤ magSq q := by unfold magSq; positivity
      have bnd := compressedPort_bound P 0 (magSq q) delta (by norm_num) hL hd hg
      let f := fun r : ℝ×ℝ => compressedPort P (x+r.1+r.2) (magSq q)^2
      have hi : ∫ r, pairBody P x 0 (r,q) ∂exposureMeasure a b =
          ∫ r, f r ∂exposureMeasure a b := by
        apply integral_congr_ae
        filter_upwards with r
        unfold pairBody f
        simp only [add_zero]
        rw [pow_two]
      rw [hi]
      have hf : Integrable f (exposureMeasure a b) := by
        have hc : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
        have hm := measurable_compressed P
        refine (integrable_const (((magSq q+delta)⁻¹)^2 : ℝ)).mono' ?_ ?_
        · have Hm : Measurable f := by unfold f; fun_prop
          exact Hm.aestronglyMeasurable
        · filter_upwards [exposure_support_inner a b] with r hr
          have hc' : 0 ≤ x+r.1+r.2 := by linarith [hr.1.1,hr.2.1]
          have hG := compressedPort_bound P (x+r.1+r.2) (magSq q) delta hc' hL hd hg
          unfold f
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ hG.1.le hG.2 2
      unfold exposureMeasure at *
      rw [integral_prod _ hf]
      simp_rw [← intervalIntegral.integral_of_le ha, ← intervalIntegral.integral_of_le hb]
      exact pointwise_calibration P x a b (magSq q) delta hb ha hx hL hd hg
    _ = _ := radial_square_integral _

def guideWorkJ (P : Support ℝ) (x a b : ℝ) : ℝ :=
  (∫ L in Ioi (0:ℝ), staticDensity P x a b L)/(8*Real.pi)

/-- The zero-frequency calibration of rev:pair and post:mass, for finite
visible support, positive gap, prescribed reciprocal response, rectangular
load distributions. No assumption that the value equals the static work. -/
theorem pair_calibration (P : Support ℝ) (M x a b delta : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    HasDerivWithinAt (pairKernelZ P M x a b) (M*guideWorkJ P x a b/(4*Real.pi))
      (Ioi 0) 0 := by
  have H := pair_derivative_integral P M x a b delta hx hd hg
  rw [pair_zero_static P x a b delta hx ha hb hd hg] at H
  convert H using 1
  unfold guideWorkJ
  field_simp [Real.pi_ne_zero]
  ring

#print axioms rectangular_load_log
#print axioms radial_square_integral
#print axioms pair_integral_continuousAt_zero
#print axioms pair_calibration

end SAQG.Full.Dynamics
