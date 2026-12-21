import Dynamics.MixedPairMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Source eqs:section/ord:order, lower comparison. At fixed positive
total proper time, the pair samples the actual loaded port on both
subintervals of that same time. The radial bias and the strict
covariance are proved with the physical unit-interval measure. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics

def fractionRadius (u : ℝ) : ℝ := |u-1/2|

def portTimeHeat {ι : Type*} [Fintype ι] (p m : ι→ℝ) (t : ℝ) : ℝ :=
  ∑ i, p i*Real.exp (-m i*t)

def pairTimeBias {ι : Type*} [Fintype ι] (p m : ι→ℝ) (T u : ℝ) : ℝ :=
  portTimeHeat p m (T*u)*portTimeHeat p m (T*(1-u))

theorem pairTimeBias_continuous {ι : Type*} [Fintype ι] (p m : ι→ℝ) (T : ℝ) :
    Continuous (pairTimeBias p m T) := by
  unfold pairTimeBias portTimeHeat
  fun_prop

private def centreTerm {ι : Type*} (p m : ι→ℝ) (T u : ℝ) (i j : ι) : ℝ :=
  p i*p j*Real.exp (-(T/2)*(m i+m j))*Real.cosh (T*(m i-m j)*(u-1/2))

/-- Symmetrizing the true ordered pair replaces its signed mass
difference by cosh. This gives the radial bias directly, without
assuming log-convexity or a fitted heat profile. -/
theorem pairTimeBias_cosh {ι : Type*} [Fintype ι] (p m : ι→ℝ) (T u : ℝ) :
    pairTimeBias p m T u = ∑ i, ∑ j, centreTerm p m T u i j := by
  let f := fun i j : ι => (p i*Real.exp (-m i*(T*u)))*(p j*Real.exp (-m j*(T*(1-u))))
  have h0 : pairTimeBias p m T u = ∑ i, ∑ j, f i j := by
    unfold pairTimeBias portTimeHeat f
    simp_rw [Finset.sum_mul,Finset.mul_sum]
  have hSwap : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  have h (i j : ι) : centreTerm p m T u i j = (f i j+f j i)/2 := by
    unfold centreTerm f
    rw [Real.cosh_eq]
    have h1 : -m i*(T*u)+ -m j*(T*(1-u)) =
        -(T/2)*(m i+m j)+ -(T*(m i-m j)*(u-1/2)) := by ring
    have h2 : -m j*(T*u)+ -m i*(T*(1-u)) =
        -(T/2)*(m i+m j)+ T*(m i-m j)*(u-1/2) := by ring
    rw [show p i*Real.exp (-m i*(T*u))*(p j*Real.exp (-m j*(T*(1-u)))) =
      (p i*p j)*Real.exp (-m i*(T*u)+ -m j*(T*(1-u))) by rw [Real.exp_add]; ring,
      show p j*Real.exp (-m j*(T*u))*(p i*Real.exp (-m i*(T*(1-u)))) =
      (p i*p j)*Real.exp (-m j*(T*u)+ -m i*(T*(1-u))) by rw [Real.exp_add]; ring,
      h1,h2,Real.exp_add,Real.exp_add]
    ring
  rw [h0]
  have hsum : (∑ i, ∑ j, centreTerm p m T u i j) =
      ((∑ i, ∑ j, f i j)+(∑ i, ∑ j, f j i))/2 := by
    simp_rw [h,div_eq_mul_inv,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  rw [hsum,hSwap]
  ring

private theorem centreTerm_radial_mono {ι : Type*} (p m : ι→ℝ) (T u v : ℝ) (i j : ι)
    (hp : ∀ i, 0 ≤ p i) (h : fractionRadius u ≤ fractionRadius v) :
    centreTerm p m T u i j ≤ centreTerm p m T v i j := by
  unfold centreTerm
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (hp i) (hp j)) (Real.exp_pos _).le)
  rw [Real.cosh_le_cosh]
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg T) (abs_nonneg (m i-m j)))

theorem pairTimeBias_radial_mono {ι : Type*} [Fintype ι] (p m : ι→ℝ) (T u v : ℝ)
    (hp : ∀ i, 0 ≤ p i) (h : fractionRadius u ≤ fractionRadius v) :
    pairTimeBias p m T u ≤ pairTimeBias p m T v := by
  rw [pairTimeBias_cosh,pairTimeBias_cosh]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => centreTerm_radial_mono p m T u v i j hp h))

theorem pairTimeBias_radial_strict {ι : Type*} [Fintype ι] (p m : ι→ℝ) (T u v : ℝ)
    (hT : 0 < T) (hp : ∀ i, 0 ≤ p i)
    (hs : ∃ i j, 0 < p i ∧ 0 < p j ∧ m i ≠ m j) (h : fractionRadius u < fractionRadius v) :
    pairTimeBias p m T u < pairTimeBias p m T v := by
  obtain ⟨i,j,hi,hj,hij⟩ := hs
  rw [pairTimeBias_cosh,pairTimeBias_cosh]
  have hpair : centreTerm p m T u i j < centreTerm p m T v i j := by
    unfold centreTerm
    apply mul_lt_mul_of_pos_left _ (mul_pos (mul_pos hi hj) (Real.exp_pos _))
    rw [Real.cosh_lt_cosh]
    simp only [abs_mul]
    exact mul_lt_mul_of_pos_left h (mul_pos (abs_pos.2 hT.ne') (abs_pos.2 (sub_ne_zero.2 hij)))
  have hrow : (∑ k, centreTerm p m T u i k) < ∑ k, centreTerm p m T v i k :=
    Finset.sum_lt_sum (fun k _ => centreTerm_radial_mono p m T u v i k hp h.le)
      ⟨j,Finset.mem_univ j,hpair⟩
  exact Finset.sum_lt_sum
    (fun k _ => Finset.sum_le_sum (fun j _ => centreTerm_radial_mono p m T u v k j hp h.le))
    ⟨i,Finset.mem_univ i,hrow⟩

private theorem parameter_continuous_integrable {g : ℝ→ℝ} (hg : Continuous g) :
    Integrable g parameterMeasure := by
  unfold parameterMeasure
  exact (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private theorem parameter_small_rect_pos :
    0 < (parameterMeasure.prod parameterMeasure) (Ioo (0:ℝ) (1/8) ×ˢ Ioo (3/8:ℝ) (5/8)) := by
  letI : IsProbabilityMeasure parameterMeasure := parameter_probability
  have hA : Ioo (0:ℝ) (1/8) ⊆ Ioc 0 1 := by
    intro q hq
    exact ⟨hq.1, by linarith [hq.2]⟩
  have hB : Ioo (3/8:ℝ) (5/8) ⊆ Ioc 0 1 := by
    intro q hq
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  rw [Measure.prod_prod]
  apply ENNReal.mul_pos_iff.2
  constructor
  · unfold parameterMeasure
    rw [Measure.restrict_apply measurableSet_Ioo,Set.inter_eq_left.2 hA,Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by norm_num)
  · unfold parameterMeasure
    rw [Measure.restrict_apply measurableSet_Ioo,Set.inter_eq_left.2 hB,Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by norm_num)

/-- Strict covariance under the actual uniform fraction, proved
through a nonnegative double integral and a positive rectangle. -/
theorem parameter_radial_covariance_strict (f g : ℝ→ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ u v, u ∈ Ioo (0:ℝ) 1 → v ∈ Ioo (0:ℝ) 1 → fractionRadius u ≤ fractionRadius v → f u ≤ f v)
    (hg₀ : ∀ u v, u ∈ Ioo (0:ℝ) 1 → v ∈ Ioo (0:ℝ) 1 → fractionRadius u ≤ fractionRadius v → g u ≤ g v)
    (hf₁ : ∀ u v, u ∈ Ioo (0:ℝ) 1 → v ∈ Ioo (0:ℝ) 1 → fractionRadius u < fractionRadius v → f u < f v)
    (hg₁ : ∀ u v, u ∈ Ioo (0:ℝ) 1 → v ∈ Ioo (0:ℝ) 1 → fractionRadius u < fractionRadius v → g u < g v) :
    (∫ u, f u ∂parameterMeasure)*(∫ u, g u ∂parameterMeasure) <
      (∫ u, f u*g u ∂parameterMeasure) := by
  let μ := parameterMeasure
  letI : IsProbabilityMeasure μ := parameter_probability
  let F := fun uv : ℝ×ℝ => (f uv.1-f uv.2)*(g uv.1-g uv.2)
  let FG := fun u => f u*g u
  have hif := parameter_continuous_integrable hf
  have hig := parameter_continuous_integrable hg
  have hfg : Integrable FG μ := parameter_continuous_integrable (hf.mul hg)
  have h1 := hfg.comp_fst μ
  have h2 := hif.mul_prod hig
  have h3 := hig.mul_prod hif
  have h4 := hfg.comp_snd μ
  have hEq (uv : ℝ×ℝ) :
    F uv=FG uv.1-f uv.1*g uv.2-g uv.1*f uv.2+FG uv.2 := by unfold F FG; ring
  have hI : Integrable F (μ.prod μ) := by
    simp only [funext hEq]
    exact ((h1.sub h2).sub h3).add h4
  have hA : ∀ᵐ uv ∂μ.prod μ, uv.1 ∈ Ioo (0:ℝ) 1 ∧ uv.2 ∈ Ioo (0:ℝ) 1 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).2 ?_
    filter_upwards [parameter_ae] with u hu
    exact parameter_ae.mono (fun v hv => ⟨hu,hv⟩)
  have h0 : 0 ≤ᵐ[μ.prod μ] F := by
    filter_upwards [hA] with uv huv
    unfold F
    rcases le_total (fractionRadius uv.1) (fractionRadius uv.2) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf₀ _ _ huv.1 huv.2 h))
        (sub_nonpos.2 (hg₀ _ _ huv.1 huv.2 h))
    · exact mul_nonneg (sub_nonneg.2 (hf₀ _ _ huv.2 huv.1 h)) (sub_nonneg.2 (hg₀ _ _ huv.2 huv.1 h))
  have hR : Ioo (0:ℝ) (1/8) ×ˢ Ioo (3/8:ℝ) (5/8) ⊆ Function.support F := by
    intro uv hu
    have hu' : uv.1 ∈ Ioo (0:ℝ) 1 := ⟨hu.1.1,by linarith [hu.1.2]⟩
    have hv' : uv.2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hu.2.1],by linarith [hu.2.2]⟩
    have hr : fractionRadius uv.2 < fractionRadius uv.1 := by
      unfold fractionRadius
      have hu0 : uv.1-1/2 < 0 := by linarith [hu.1.2]
      rw [abs_of_neg hu0]
      refine abs_lt.2 ⟨?_,?_⟩ <;> linarith [hu.1.2,hu.2.1,hu.2.2]
    exact (mul_pos (sub_pos.2 (hf₁ _ _ hv' hu' hr)) (sub_pos.2 (hg₁ _ _ hv' hu' hr))).ne'
  have hp : 0 < ∫ uv, F uv ∂(μ.prod μ) :=
    (integral_pos_iff_support_of_nonneg_ae h0 hI).2
      (parameter_small_rect_pos.trans_le (measure_mono hR))
  simp only [funext hEq] at hp
  have H0 := integral_add ((h1.sub h2).sub h3) h4
  have H1 := integral_sub (h1.sub h2) h3
  have H2 := integral_sub h1 h2
  simp only [Pi.sub_apply] at H0 H1 H2
  rw [H0,H1,H2,integral_prod_mul (μ:=μ) (ν:=μ) f g,integral_prod_mul (μ:=μ) (ν:=μ) g f] at hp
  have h11 : (∫ uv, FG uv.1 ∂(μ.prod μ)) = ∫ u, FG u ∂μ := by
    rw [integral_prod _ h1]
    simp only [integral_const,probReal_univ,one_smul]
  have h44 : (∫ uv, FG uv.2 ∂(μ.prod μ)) = ∫ u, FG u ∂μ := by
    rw [integral_prod _ h4]
    simp only [integral_const,probReal_univ,one_smul]
  rw [h11,h44,mul_comm (∫ u, g u ∂μ)] at hp
  exact (sub_pos.1 (by linarith : 0 < (∫ u, FG u ∂μ)-(∫ u, f u ∂μ)*(∫ u, g u ∂μ)))

def fractionProbe (T z u : ℝ) : ℝ := Real.exp (-z*T*parameterFraction u)

theorem fractionProbe_radial_mono (T z u v : ℝ) (hT : 0 ≤ T) (hz : 0 ≤ z)
    (h : fractionRadius u ≤ fractionRadius v) :
    fractionProbe T z u ≤ fractionProbe T z v := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  simp only [fractionRadius,sq_abs] at hs
  have hM := mul_nonneg (mul_nonneg hz hT) (sub_nonneg.2 hs)
  unfold fractionProbe parameterFraction
  exact Real.exp_le_exp.2 (by nlinarith [hM])

theorem fractionProbe_radial_strict (T z u v : ℝ) (hT : 0 < T) (hz : 0 < z)
    (h : fractionRadius u < fractionRadius v) :
    fractionProbe T z u < fractionProbe T z v := by
  have hs := pow_lt_pow_left₀ h (abs_nonneg _) (by decide : 2 ≠ 0)
  simp only [fractionRadius,sq_abs] at hs
  have hM := mul_pos (mul_pos hz hT) (sub_pos.2 hs)
  unfold fractionProbe parameterFraction
  exact Real.exp_lt_exp.2 (by nlinarith [hM])

theorem actualLoadedPairFraction_exp_strict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SpectralPort ι) (c T z : ℝ) (hc : 0 ≤ c) (hT : 0 < T) (hz : 0 < z)
    (hvis : let P := loadedPort S c hc; ∃ i j, 0 < P.p i ∧ 0 < P.p j ∧ P.mass i ≠ P.mass j) :
    let P := loadedPort S c hc
    let W := pairTimeBias P.p P.mass T
    (∫ u, W u ∂parameterMeasure)*(∫ u, fractionProbe T z u ∂parameterMeasure) <
      (∫ u, W u*fractionProbe T z u ∂parameterMeasure) := by
  intro P W
  refine parameter_radial_covariance_strict W (fractionProbe T z) (pairTimeBias_continuous _ _ _) (by
    unfold fractionProbe parameterFraction; fun_prop) ?_ ?_ ?_ ?_
  · exact fun u v _ _ h => pairTimeBias_radial_mono P.p P.mass T u v P.p_nonneg h
  · exact fun u v _ _ h => fractionProbe_radial_mono T z u v hT.le hz.le h
  · exact fun u v _ _ h => pairTimeBias_radial_strict P.p P.mass T u v hT P.p_nonneg hvis h
  · exact fun u v _ _ h => fractionProbe_radial_strict T z u v hT hz h

def fractionTimePower (T : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (T*parameterFraction u)^n

theorem fractionTimePower_radial_strict (T u v : ℝ) (n : ℕ) (hT : 0 < T) (hn : n ≠ 0)
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (h : fractionRadius u < fractionRadius v) : fractionTimePower T n v < fractionTimePower T n u := by
  have hs := pow_lt_pow_left₀ h (abs_nonneg _) (by decide : 2 ≠ 0)
  simp only [fractionRadius,sq_abs] at hs
  have H : parameterFraction v < parameterFraction u := by unfold parameterFraction; nlinarith
  have hv' : 0 ≤ parameterFraction v :=
    mul_nonneg hv.1.le (sub_nonneg.2 hv.2.le)
  exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left H hT) (mul_nonneg hT.le hv') hn

theorem actualLoadedPairFraction_moment_strict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SpectralPort ι) (c T : ℝ) (n : ℕ) (hc : 0 ≤ c) (hT : 0 < T) (hn : n ≠ 0)
    (hvis : let P := loadedPort S c hc; ∃ i j, 0 < P.p i ∧ 0 < P.p j ∧ P.mass i ≠ P.mass j) :
    let P := loadedPort S c hc
    let W := pairTimeBias P.p P.mass T
    (∫ u, W u*fractionTimePower T n u ∂parameterMeasure) <
      (∫ u, W u ∂parameterMeasure)*(∫ u, fractionTimePower T n u ∂parameterMeasure) := by
  intro P W
  let g := fun u => -(fractionTimePower T n u)
  have hg : Continuous g := by unfold g fractionTimePower parameterFraction; fun_prop
  have hMon (u v : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (h : fractionRadius u ≤ fractionRadius v) :
      g u ≤ g v := by
    rcases lt_or_eq_of_le h with h | h
    · exact neg_le_neg (fractionTimePower_radial_strict T u v n hT hn hu hv h).le
    · unfold g fractionTimePower
      have he := congrArg (fun r : ℝ => r^2) h
      simp only [fractionRadius,sq_abs] at he
      rw [show parameterFraction u = parameterFraction v by unfold parameterFraction; nlinarith]
  have hStr (u v : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (h : fractionRadius u < fractionRadius v) :
      g u < g v := neg_lt_neg (fractionTimePower_radial_strict T u v n hT hn hu hv h)
  have H := parameter_radial_covariance_strict W g (pairTimeBias_continuous _ _ _) hg
    (fun u v _ _ h => pairTimeBias_radial_mono P.p P.mass T u v P.p_nonneg h) hMon
    (fun u v _ _ h => pairTimeBias_radial_strict P.p P.mass T u v hT P.p_nonneg hvis h) hStr
  unfold g at H
  simp only [mul_neg,integral_neg] at H
  exact neg_lt_neg_iff.1 H

#print axioms pairTimeBias_cosh
#print axioms pairTimeBias_radial_strict
#print axioms parameter_radial_covariance_strict
#print axioms actualLoadedPairFraction_exp_strict
#print axioms actualLoadedPairFraction_moment_strict
end SAQG.Full.Dynamics
