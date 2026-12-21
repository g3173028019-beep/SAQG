import Dynamics.RingLinePair
import Causal.Response
import Mathlib.Analysis.PSeries

/-! The actual finite Euclidean two-propagator probe (len:kernel),
including nonzero external spatial transfer. The same measured
loaded column is used twice. Ordinary frequency integration and
the discrete mode sum are absolutely convergent. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum SAQG.Causal
namespace SAQG.Full.Dynamics

set_option maxHeartbeats 700000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def loadedRingProbeBody (S : SpectralPort ι) (c θ l p : ℝ) (h n : ℤ) (w : ℝ) : ℝ :=
  compressedPort S.dynamics c (w^2+ringMomentum θ l n^2) *
  compressedPort S.dynamics c ((w+p)^2+ringMomentum θ l (n+h)^2)

def loadedRingProbeMode (S : SpectralPort ι) (c θ l p : ℝ) (h n : ℤ) : ℝ :=
  ∫ w, loadedRingProbeBody S c θ l p h n w

def loadedRingProbeBubble (S : SpectralPort ι) (c θ l p : ℝ) (h : ℤ) : ℝ :=
  (2/l)*∑' n : ℤ, loadedRingProbeMode S c θ l p h n

def loadedRingProbeKernel (S : SpectralPort ι) (M x a b θ l p : ℝ) (h : ℤ) : ℝ :=
  (M/(32*Real.pi^2))*(p^2+probeMomentum l h^2) *
    ∫ q, loadedRingProbeBubble S (x+q.1+q.2) θ l p h ∂exposureMeasure a b

private theorem line_sub_integrable (A B p : ℝ) (ha : 0 < A) (hb : 0 < B) :
    Integrable (linePairBody A B p) := by
  have hA := lineResolventSquare_integrable A ha
  have hB := (lineResolventSquare_integrable B hb).comp_add_right p
  apply ((hA.add hB).const_mul (1/2:ℝ)).mono'
  · unfold linePairBody
    fun_prop
  · filter_upwards with w
    unfold linePairBody lineResolventSquare
    have h1 : 0 ≤ (w^2+A)⁻¹ := by positivity
    have h2 : 0 ≤ ((w+p)^2+B)⁻¹ := by positivity
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg h1 h2),← inv_pow,← inv_pow]
    nlinarith [sq_nonneg ((w^2+A)⁻¹-((w+p)^2+B)⁻¹)]

def loadedRingResolvedMode (S : SpectralPort ι) (c θ l p : ℝ) (hc : 0 ≤ c)
    (h n : ℤ) : ℝ :=
  ∑ ij : ι×ι, loadedPairWeight S c hc ij.1 ij.2 *
    ((Real.pi/2)*∫ u in (0:ℝ)..1,
      ((linePairDenominator
        (ringMomentum θ l n^2+(loadedPort S c hc).mass ij.1)
        (ringMomentum θ l (n+h)^2+(loadedPort S c hc).mass ij.2) p u)^(3/2:ℝ))⁻¹)

private theorem weighted_line_pair
    (A B f g : ι → ℝ) (p : ℝ) (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j) :
    (∫ w : ℝ, (∑ i, f i/(w^2+A i)) * (∑ j, g j/((w+p)^2+B j))) =
      ∑ ij : ι×ι, (f ij.1*g ij.2) *
        ((Real.pi/2)*∫ u in (0:ℝ)..1,
          ((linePairDenominator (A ij.1) (B ij.2) p u)^(3/2:ℝ))⁻¹) := by
  let H := fun (ij : ι×ι) w => (f ij.1*g ij.2)*linePairBody (A ij.1) (B ij.2) p w
  have he (w : ℝ) :
      (∑ i, f i/(w^2+A i)) * (∑ j, g j/((w+p)^2+B j)) = ∑ ij, H ij w := by
    rw [Finset.sum_mul,← Finset.univ_product_univ,Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold H linePairBody
    ring
  rw [integral_congr_ae (ae_of_all _ he), integral_finsetSum _ (fun ij _ =>
      (line_sub_integrable _ _ p (hA ij.1) (hB ij.2)).const_mul (f ij.1*g ij.2))]
  refine Finset.sum_congr rfl (fun ij _ => ?_)
  unfold H
  rw [integral_const_mul,line_pair_feynman _ _ p (hA ij.1) (hB ij.2)]

/-- Every ordered pair probes the two distinct axial momenta. The
frequency shift is the checked one-dimensional Feynman translation;
the original outgoing line is retained rather than shifted by hand. -/
theorem loadedRingProbe_mode_exact (S : SpectralPort ι) (c θ l p : ℝ) (hc : 0 ≤ c)
    (h n : ℤ) : loadedRingProbeMode S c θ l p h n =
      loadedRingResolvedMode S c θ l p hc h n := by
  let P := loadedPort S c hc
  let A := fun i => ringMomentum θ l n^2+P.mass i
  let B := fun j => ringMomentum θ l (n+h)^2+P.mass j
  have hA (i : ι) : 0 < A i := add_pos_of_nonneg_of_pos (sq_nonneg _) (P.positive i)
  have hB (i : ι) : 0 < B i := add_pos_of_nonneg_of_pos (sq_nonneg _) (P.positive i)
  have he (w : ℝ) : loadedRingProbeBody S c θ l p h n w =
      (∑ i, P.p i/(w^2+A i)) * (∑ j, P.p j/((w+p)^2+B j)) := by
    have H1 := loaded_spectral_port S c (w^2+ringMomentum θ l n^2) hc (by positivity)
    have H2 := loaded_spectral_port S c ((w+p)^2+ringMomentum θ l (n+h)^2) hc (by positivity)
    unfold loadedRingProbeBody
    simpa only [A,B,P,add_assoc] using congrArg₂ (·*·) H1 H2
  calc
    _ = ∫ w : ℝ, (∑ i, P.p i/(w^2+A i)) * (∑ j, P.p j/((w+p)^2+B j)) :=
      integral_congr_ae (ae_of_all _ he)
    _ = _ := weighted_line_pair A B P.p P.p p hA hB

/-- Completing the spatial square keeps the precise discrete probe
and the fractional Feynman shift of the physical incoming momentum. -/
theorem finiteRing_pairDenominator_completed (θ l p A B u : ℝ) (h n : ℤ) :
    linePairDenominator (ringMomentum θ l n^2+A) (ringMomentum θ l (n+h)^2+B) p u =
      (ringMomentum θ l n+u*probeMomentum l h)^2 +
        mix u A B+parameterFraction u*(p^2+probeMomentum l h^2) := by
  rw [← ring_momentum_shift θ l n h]
  unfold linePairDenominator mix parameterFraction
  ring

private theorem loadedRingProbeBody_bound (S : SpectralPort ι)
    (c θ l p δ w : ℝ) (h n : ℤ) (hc : 0 ≤ c) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    ‖loadedRingProbeBody S c θ l p h n w‖ ≤
      (1/2)*(lineResolventSquare (δ+ringMomentum θ l n^2) w+
        lineResolventSquare (δ+ringMomentum θ l (n+h)^2) (w+p)) := by
  let k1 := ringMomentum θ l n
  let k2 := ringMomentum θ l (n+h)
  have H1 := compressedPort_bound S.dynamics c (w^2+k1^2) δ hc (by positivity) hd (S.dynamics_gap δ hg)
  have H2 := compressedPort_bound S.dynamics c ((w+p)^2+k2^2) δ hc (by positivity) hd (S.dynamics_gap δ hg)
  let u := (w^2+k1^2+δ)⁻¹
  let v := ((w+p)^2+k2^2+δ)⁻¹
  have hp : 0 < loadedRingProbeBody S c θ l p h n w := mul_pos H1.1 H2.1
  rw [Real.norm_of_nonneg hp.le]
  calc
    _ ≤ u*v := mul_le_mul H1.2 H2.2 H2.1.le (by positivity)
    _ ≤ (1/2)*(u^2+v^2) := by nlinarith [sq_nonneg (u-v)]
    _ = _ := by unfold u v k1 k2 lineResolventSquare; simp only [inv_pow,add_left_comm,add_comm]

private theorem loadedRingProbeBody_measurable (S : SpectralPort ι)
    (θ l p : ℝ) (h n : ℤ) :
    Measurable (fun q : ℝ×ℝ => loadedRingProbeBody S q.1 θ l p h n q.2) := by
  let F : ℝ×ℝ → ℝ := fun q => compressedPort S.dynamics q.1 q.2
  let g1 : ℝ×ℝ → ℝ×ℝ := fun q => (q.1,q.2^2+ringMomentum θ l n^2)
  let g2 : ℝ×ℝ → ℝ×ℝ := fun q => (q.1,(q.2+p)^2+ringMomentum θ l (n+h)^2)
  have hF : Measurable F := measurable_compressed S.dynamics
  have h1 : Measurable g1 := by unfold g1; fun_prop
  have h2 : Measurable g2 := by unfold g2; fun_prop
  simpa only [F,g1,g2,Function.comp_def,Pi.mul_def,loadedRingProbeBody] using
    (hF.comp h1).mul (hF.comp h2)

theorem loadedRingProbeBody_integrable (S : SpectralPort ι)
    (c θ l p δ : ℝ) (h n : ℤ) (hc : 0 ≤ c) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    Integrable (loadedRingProbeBody S c θ l p h n) := by
  let d := fun n => δ+ringMomentum θ l n^2
  have hD (n : ℤ) : 0 < d n := add_pos_of_pos_of_nonneg hd (sq_nonneg _)
  have hA := lineResolventSquare_integrable (d n) (hD n)
  have hB := (lineResolventSquare_integrable (d (n+h)) (hD (n+h))).comp_add_right p
  have hm : Measurable (loadedRingProbeBody S c θ l p h n) := by
    simpa only [Function.comp_def] using (loadedRingProbeBody_measurable S θ l p h n).comp
      (show Measurable (fun w : ℝ => (c,w)) by fun_prop)
  exact ((hA.add hB).const_mul (1/2:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun w => loadedRingProbeBody_bound S c θ l p δ w h n hc hd hg))

private theorem ring_mass_inv_summable (θ l δ : ℝ) (hl : 0 < l) (hd : 0 < δ) :
    Summable (fun n : ℤ => (δ+ringMomentum θ l n^2)⁻¹) := by
  let s := 2*Real.pi/l
  let q := θ/l
  let C := 2+2*q^2/δ
  have hs : 0 < s := by unfold s; positivity
  have hC : 0 < C := by unfold C; positivity
  have hB (n : ℤ) : (δ+(s*(n:ℝ)+q)^2)⁻¹ ≤ C*(δ+(s*(n:ℝ))^2)⁻¹ := by
    have H0 : δ+(s*(n:ℝ))^2 ≤ 2*(δ+(s*(n:ℝ)+q)^2)+2*q^2 := by
      nlinarith [sq_nonneg (s*(n:ℝ)+2*q)]
    have H1 : 2*q^2 ≤ (2*q^2/δ)*(δ+(s*(n:ℝ)+q)^2) := by
      calc
        _ = (2*q^2/δ)*δ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (s*(n:ℝ)+q)]) (by positivity)
    have H : δ+(s*(n:ℝ))^2 ≤ C*(δ+(s*(n:ℝ)+q)^2) := by
      unfold C
      rw [add_mul]
      exact H0.trans (add_le_add_right H1 _)
    have h1 : 0 < δ+(s*(n:ℝ))^2 := by positivity
    have h2 : 0 < δ+(s*(n:ℝ)+q)^2 := by positivity
    rw [← one_div,← one_div,mul_one_div]
    exact (div_le_div_iff₀ h2 h1).2 (by simpa only [one_mul] using H)
  have hSeries := ((Real.summable_one_div_int_pow (p:=2)).2 (by norm_num)).mul_left (C/s^2)
  have h0 : Summable (fun n : ℤ => if n = 0 then δ⁻¹ else 0) :=
    (hasSum_ite_eq 0 δ⁻¹).summable
  refine (hSeries.add h0).of_nonneg_of_le (fun n => by positivity) ?_
  intro n
  by_cases hn : n = 0
  · subst n
    norm_num only [Int.cast_zero,zero_pow,div_zero,mul_zero,ite_true,zero_add]
    exact inv_anti₀ hd (le_add_of_nonneg_right (sq_nonneg _))
  have nreal : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hN : 0 < (s*(n:ℝ))^2 := sq_pos_of_ne_zero (mul_ne_zero hs.ne' nreal)
  have he : ringMomentum θ l n = s*(n:ℝ)+q := by
    unfold ringMomentum s q
    ring
  rw [he]
  have H := mul_le_mul_of_nonneg_left (inv_anti₀ hN (le_add_of_nonneg_left hd.le)) hC.le
  calc
    _ ≤ C*(δ+(s*(n:ℝ))^2)⁻¹ := hB n
    _ ≤ C*((s*(n:ℝ))^2)⁻¹ := H
    _ = (C/s^2)*(1/(n:ℝ)^2)+(if n=0 then δ⁻¹ else 0) := by
      rw [if_neg hn]
      ring

private theorem ring_square_integral_summable (θ l δ : ℝ) (hl : 0 < l) (hd : 0 < δ) :
    Summable (fun n : ℤ => ∫ w, lineResolventSquare (δ+ringMomentum θ l n^2) w) := by
  let d := fun n => δ+ringMomentum θ l n^2
  let C := Real.pi/(2*Real.sqrt δ)
  refine ((ring_mass_inv_summable θ l δ hl hd).mul_left C).of_nonneg_of_le
    (fun n => integral_nonneg (fun _ => by unfold lineResolventSquare; positivity)) ?_
  intro n
  change (∫ w, lineResolventSquare (d n) w) ≤ C*(d n)⁻¹
  have hDn : 0 < d n := by unfold d; positivity
  have hδ : δ ≤ d n := by unfold d; exact le_add_of_nonneg_right (sq_nonneg _)
  rw [lineResolventSquare_exact (d n) hDn,show (3/2:ℝ)=1+1/2 by norm_num,
    Real.rpow_add hDn,Real.rpow_one,← Real.sqrt_eq_rpow]
  have Hd : C*(d n)⁻¹ = Real.pi/(2*d n*Real.sqrt δ) := by
    unfold C
    field_simp
  rw [Hd,← mul_assoc]
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ) (by positivity))

private def ringProbeMajorant (θ l δ : ℝ) (n : ℤ) : ℝ :=
  ∫ w, lineResolventSquare (δ+ringMomentum θ l n^2) w

private theorem loadedRingProbeMode_bound (S : SpectralPort ι)
    (c θ l p δ : ℝ) (h n : ℤ) (hc : 0 ≤ c)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    ‖loadedRingProbeMode S c θ l p h n‖ ≤
      (1/2)*(ringProbeMajorant θ l δ n+ringProbeMajorant θ l δ (n+h)) := by
  let d := fun n => δ+ringMomentum θ l n^2
  let E := ringProbeMajorant θ l δ
  have hD (n : ℤ) : 0 < d n := by unfold d; positivity
  have hA := lineResolventSquare_integrable (d n) (hD n)
  have hB := (lineResolventSquare_integrable (d (n+h)) (hD (n+h))).comp_add_right p
  unfold loadedRingProbeMode
  refine (norm_integral_le_integral_norm _).trans ?_
  change _ ≤ (1/2)*(E n+E (n+h))
  have H := integral_mono
    (loadedRingProbeBody_integrable S c θ l p δ h n hc hd hg).norm
    ((hA.add hB).const_mul (1/2:ℝ))
    (fun w => loadedRingProbeBody_bound S c θ l p δ w h n hc hd hg)
  rw [integral_const_mul,integral_add' hA hB,
    integral_add_right_eq_self (lineResolventSquare (d (n+h))) p] at H
  exact H

/-- The actual finite-ring probe is absolutely summable at every
real temporal frequency and integer outgoing transfer. Translation
of the positive square envelope occurs only inside an integrable
frequency integral and a separately proved summable mode series. -/
theorem loadedRingProbe_mode_summable (S : SpectralPort ι)
    (c θ l p δ : ℝ) (h : ℤ) (hc : 0 ≤ c) (hl : 0 < l)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    Summable (fun n : ℤ => loadedRingProbeMode S c θ l p h n) := by
  let E := ringProbeMajorant θ l δ
  have hs : Summable E := ring_square_integral_summable θ l δ hl hd
  have hs' : Summable (fun n : ℤ => E (n+h)) := hs.comp_injective (ringSumShift h).injective
  exact ((hs.add hs').mul_left (1/2:ℝ)).of_norm_bounded
    (fun n => loadedRingProbeMode_bound S c θ l p δ h n hc hd hg)

theorem loadedRingProbe_resolved (S : SpectralPort ι) (c θ l p : ℝ)
    (hc : 0 ≤ c) (h : ℤ) :
    loadedRingProbeBubble S c θ l p h =
      (2/l)*∑' n : ℤ, loadedRingResolvedMode S c θ l p hc h n := by
  unfold loadedRingProbeBubble
  simp_rw [loadedRingProbe_mode_exact S c θ l p hc h]

/-- Uniform in frequency, integer transfer, and all nonnegative
physical loads: the norm is controlled by the unshifted square. -/
theorem loadedRingProbeBubble_bound (S : SpectralPort ι)
    (c θ l p δ : ℝ) (h : ℤ) (hc : 0 ≤ c) (hl : 0 < l)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    ‖loadedRingProbeBubble S c θ l p h‖ ≤ (2/l)*(∑' n, ringProbeMajorant θ l δ n) := by
  let E := ringProbeMajorant θ l δ
  have hs : Summable E := ring_square_integral_summable θ l δ hl hd
  have hs' : Summable (fun n : ℤ => E (n+h)) := hs.comp_injective (ringSumShift h).injective
  have H := (hs.add hs').mul_left (1/2:ℝ)
  have hb (n : ℤ) := loadedRingProbeMode_bound S c θ l p δ h n hc hd hg
  have hsum := H.of_nonneg_of_le (fun n => norm_nonneg _) hb
  unfold loadedRingProbeBubble
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)/l)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  have hT := hsum.tsum_le_tsum hb H
  refine hT.trans_eq ?_
  rw [tsum_mul_left,hs.tsum_add hs',ring_sum_invariant E h]
  ring

theorem loadedRingProbeBubble_measurable (S : SpectralPort ι) (θ l p : ℝ) (h : ℤ) :
    Measurable (fun c => loadedRingProbeBubble S c θ l p h) := by
  unfold loadedRingProbeBubble
  apply Measurable.const_mul
  apply Measurable.tsum
  intro n
  exact ((loadedRingProbeBody_measurable S θ l p h n).stronglyMeasurable.integral_prod_right').measurable

theorem loadedRingProbe_exposure_integrable (S : SpectralPort ι)
    (x a b θ l p δ : ℝ) (h : ℤ) (hx : 0 ≤ x) (hl : 0 < l)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    Integrable (fun q => loadedRingProbeBubble S (x+q.1+q.2) θ l p h) (exposureMeasure a b) := by
  letI : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  apply (integrable_const ((2/l)*(∑' n, ringProbeMajorant θ l δ n))).mono'
  · exact ((loadedRingProbeBubble_measurable S θ l p h).comp
      (show Measurable (fun q : ℝ×ℝ => x+q.1+q.2) by fun_prop)).aestronglyMeasurable
  · filter_upwards [exposure_support_inner a b] with q hq
    exact loadedRingProbeBubble_bound S (x+q.1+q.2) θ l p δ h
      (by linarith [hq.1.1,hq.2.1]) hl hd hg

/-- Source len:kernel with the original measured rectangular loads,
after the separately derived paired numerator is specified. -/
theorem loadedRingProbe_kernel_exact (S : SpectralPort ι)
    (M x a b θ l p : ℝ) (h : ℤ) (hx : 0 ≤ x) :
    loadedRingProbeKernel S M x a b θ l p h =
      (M/(32*Real.pi^2))*(p^2+probeMomentum l h^2) *
      (∫ q, if hc : 0 ≤ x+q.1+q.2 then
        (2/l)*∑' n : ℤ, loadedRingResolvedMode S (x+q.1+q.2) θ l p hc h n else 0
        ∂exposureMeasure a b) := by
  unfold loadedRingProbeKernel
  congr 1
  apply integral_congr_ae
  filter_upwards [exposure_support_inner a b] with q hq
  have hc : 0 ≤ x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
  rw [dite_eq_left hc]
  exact loadedRingProbe_resolved S (x+q.1+q.2) θ l p hc h

#print axioms loadedRingProbe_mode_exact
#print axioms loadedRingProbe_mode_summable
#print axioms loadedRingProbe_resolved
#print axioms loadedRingProbe_exposure_integrable
#print axioms loadedRingProbe_kernel_exact
end SAQG.Full.Dynamics
