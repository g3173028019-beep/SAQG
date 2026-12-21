import Release.Section33ElasticCubicTrace
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Quantitative propagation of the actual unmatched resolvent modulus
through the exact polynomial elastic density. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Filter MeasureTheory Complex Metric
open scoped Topology
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.HalfLineOptical SAQG.Release.RecordBandOptics
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.MeasuredRealBoundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem scale_elastic_cubic (F s : ℝ) (v H : ℂ) :
    s^5 * elasticCubicPolynomial F (v,H) = elasticCubicPolynomial F ((s:ℂ)*v,H) := by
  unfold elasticCubicPolynomial
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  ring

private theorem candidate_elastic_polynomial_holder (F : ℝ) (V : ℝ→ℂ) (w : ℝ→ℝ) (C B : ℝ)
    (C0 : 0≤C) (B0 : 0≤B)
    (vh : ∀ s t : ℝ, |t-s|<1 → ‖V t-V s‖≤C*Real.sqrt |t-s|)
    (vb : ∀ᶠ s : ℝ in atTop, ‖V s‖≤B/s)
    (we : ∀ᶠ s : ℝ in atTop, w s=elasticCubicPolynomial F (V s,1+(s:ℂ)*V s)) :
    ∃ D≥0, ∀ᶠ s : ℝ in atTop, ∀ t, |t-s|<1 →
      |w t-w s|≤(D/s^4)*Real.sqrt |t-s| := by
  let R := max (2*B) (1+B)
  let Domb := closedBall (0:ℂ × ℂ) R
  have sm : ContDiff ℝ 1 (elasticCubicPolynomial F) := by
    unfold elasticCubicPolynomial
    simp only [Complex.normSq_apply]
    have Fst : ContDiff ℝ 1 (Prod.fst : ℂ × ℂ → ℂ) := contDiff_fst
    have Snd : ContDiff ℝ 1 (Prod.snd : ℂ × ℂ → ℂ) := contDiff_snd
    have I₁ : ContDiff ℝ 1 (fun p : ℂ × ℂ=>p.1.im) := Complex.imCLM.contDiff.comp Fst
    have R₁ : ContDiff ℝ 1 (fun p : ℂ × ℂ=>p.1.re) := Complex.reCLM.contDiff.comp Fst
    have I₂ : ContDiff ℝ 1 (fun p : ℂ × ℂ=>p.2.im) := Complex.imCLM.contDiff.comp Snd
    have R₂ : ContDiff ℝ 1 (fun p : ℂ × ℂ=>p.2.re) := Complex.reCLM.contDiff.comp Snd
    have D₀ : ContDiff ℝ 1 (fun _ : ℂ × ℂ => 9*F/Real.pi) := contDiff_const
    have D₃ : ContDiff ℝ 1 (fun _ : ℂ × ℂ => (3:ℝ)) := contDiff_const
    exact ((D₀.mul I₁).mul ((R₂.mul R₂).add (I₂.mul I₂))).mul
      (((D₃.mul (R₁.pow 2)).sub (I₁.pow 2)).pow 2)
  have sm' : ContDiffOn ℝ 1 (elasticCubicPolynomial F) Domb := sm.contDiffOn
  obtain ⟨K,hK⟩ := sm'.exists_lipschitzOnWith
    (by decide : (1:WithTop ℕ∞)≠0) (show Convex ℝ Domb from convex_closedBall _ _) (show IsCompact Domb from isCompact_closedBall _ _)
  let D := (K:ℝ)*(2*C+B)
  have D0 : 0≤D := by unfold D; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.mp (vb.and we)
  refine ⟨D,D0,?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (T+1))] with s hs
  intro t ht
  have s2 : 2≤s := (le_max_left _ _).trans hs
  have s0 : 0<s := by linarith
  have t0 : 0<t := by linarith [(abs_lt.mp ht).1]
  have st : s/2≤t := by linarith [(abs_lt.mp ht).1]
  have ts : t≤2*s := by linarith [(abs_lt.mp ht).2]
  have sl : T≤s := by linarith [(le_max_right (2:ℝ) (T+1)).trans hs]
  have tl : T≤t := by linarith [(abs_lt.mp ht).1,(le_max_right (2:ℝ) (T+1)).trans hs]
  let X := fun a : ℝ=>((s:ℂ)*V a,1+(a:ℂ)*V a)
  have norm_scale (a : ℝ) (v : ℂ) (a0 : 0<a) :
      ‖(a:ℂ)*v‖=a*‖v‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a0]
  have pairR (a : ℝ) (a0 : 0<a) (aT : T≤a) (as : s/2≤a) : X a∈Domb := by
    have b := (hT a aT).1
    have A : ‖(s:ℂ)*V a‖≤2*B := by
      rw [norm_scale s (V a) s0]
      calc
        _ ≤ s*(B/a) := mul_le_mul_of_nonneg_left b s0.le
        _ = (s/a)*B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ a0).2 (by linarith)) B0
    have E : ‖1+(a:ℂ)*V a‖≤1+B := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one,norm_scale a (V a) a0]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left b a0.le).trans_eq (by
        field_simp [a0.ne']))
    change X a ∈ closedBall (0:ℂ × ℂ) R
    rw [mem_closedBall,dist_zero_right]
    change max ‖(s:ℂ)*V a‖ ‖1+(a:ℂ)*V a‖≤R
    exact max_le (A.trans (le_max_left _ _)) (E.trans (le_max_right _ _))
  have Xs := pairR s s0 sl (by linarith)
  have Xt := pairR t t0 tl st
  have hh : |t-s|≤Real.sqrt |t-s| := by
    have h1 : Real.sqrt |t-s|≤1 := (Real.sqrt_le_left (by norm_num)).mpr (by simpa using ht.le)
    calc
      _ = (Real.sqrt |t-s|)^2 := (Real.sq_sqrt (abs_nonneg _)).symm
      _ ≤ _ := by rw [pow_two]; exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h1
  have Hx : ‖X t-X s‖≤(2*C+B)*s*Real.sqrt |t-s| := by
    change max ‖(s:ℂ)*V t-(s:ℂ)*V s‖
      ‖(1+(t:ℂ)*V t)-(1+(s:ℂ)*V s)‖≤_
    apply max_le
    · rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s0]
      exact (mul_le_mul_of_nonneg_left (vh s t ht) s0.le).trans (by
        have H : C≤2*C+B := by linarith
        linarith only [mul_le_mul_of_nonneg_right H
          (show 0≤s*Real.sqrt |t-s| by positivity)])
    · rw [show (1+(t:ℂ)*V t)-(1+(s:ℂ)*V s)=(t:ℂ)*(V t-V s)+((t-s:ℝ):ℂ)*V s by push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos t0]
      have T : t*‖V t-V s‖≤(2*s)*(C*Real.sqrt |t-s|) :=
        mul_le_mul ts (vh s t ht) (norm_nonneg _) (by positivity)
      have E : |t-s| *‖V s‖≤B*s*Real.sqrt |t-s| := by
        have bz : B/s≤B*s := (div_le_self B0 (by linarith)).trans (by
          simpa using mul_le_mul_of_nonneg_left (show 1≤s by linarith) B0)
        exact (mul_le_mul hh ((hT s sl).1.trans bz) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      linarith only [T,E]
  have H := hK.dist_le_mul (X t) Xt (X s) Xs
  rw [Real.dist_eq,dist_eq_norm] at H
  have H' : |elasticCubicPolynomial F (X t)-elasticCubicPolynomial F (X s)|≤
      D*s*Real.sqrt |t-s| := by
    refine H.trans ((mul_le_mul_of_nonneg_left Hx K.coe_nonneg).trans_eq ?_)
    unfold D
    ring
  have Fo (a : ℝ) (h : T≤a) : elasticCubicPolynomial F (X a)=s^5*w a := by
    rw [(hT a h).2]
    exact (scale_elastic_cubic F s (V a) (1+(a:ℂ)*V a)).symm
  rw [Fo t tl,Fo s sl,←mul_sub,abs_mul,abs_of_pos (pow_pos s0 _)] at H'
  calc
    |w t-w s|≤(D*s*Real.sqrt |t-s|)/s^5 := (le_div_iff₀ (pow_pos s0 5)).2 (by
      simpa only [mul_comm (s^5)] using H')
    _ = _ := by field_simp [s0.ne']

theorem original_actual_elastic_density_short_holder (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let w := squareCutWeight S F M x a b
    ∃ D≥0, ∀ᶠ s : ℝ in atTop, ∀ t, |t-s|<1 →
      |w t-w s|≤(D/s^4)*Real.sqrt |t-s| := by
  intro Q F w
  obtain ⟨V,C,B,C0,B0,H,A,E⟩ := original_actual_elastic_cubic_trace S M x a b δ hM hx ha hb hδ hg hv hd
  exact candidate_elastic_polynomial_holder F V w C B C0 B0 H A E

#print axioms original_actual_elastic_density_short_holder
end SAQG.Release.Section33
