import Causal.Section10PlanarOrientation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! §10.4: closure of the actual three-term radial energy graph in the
ordinary Hilbert norm. A simultaneous a.e. subsequence gives one
anchor; L² convergence of the true primitive measures on every compact
interval gives an AC representative and preserves the positive-end
weight. The strip property is a conclusion, not a graph-domain input. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology ComplexConjugate InnerProductSpace
open SAQG.Foundation.LogPolar
namespace SAQG.Causal.Section10
set_option autoImplicit false
noncomputable section
abbrev RayState := Lp ℂ 2 (volume : Measure ℝ)

private theorem original_ray_L2_interval_integrable (v : RayState) (a b : ℝ) :
    IntervalIntegrable v volume a b :=
  intervalIntegrable_iff.2 (((Lp.memLp v).locallyIntegrable (by norm_num)).integrableOn_isCompact
    isCompact_uIcc |>.mono_set uIoc_subset_uIcc)

private theorem original_ray_L2_setPrimitive_continuous (a b : ℝ) :
    Continuous (fun v : RayState => ∫ y in Ioc a b, v y) := by
  let s := Ioc a b
  let u := s.indicator (fun _ : ℝ => (1:ℂ))
  have U : MemLp u 2 volume := by
    apply memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet _
    exact Or.inr (measure_Ioc_lt_top.ne)
  let T := U.toLp u
  have E (v : RayState) : (∫ y in Ioc a b, v y) = inner ℂ T v := by
    rw [L2.inner_def,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [U.coeFn_toLp] with x hx
    rw [hx]
    by_cases h : x∈s <;> simp [u,s,h,RCLike.inner_apply]
  simp_rw [E]
  exact continuous_const.inner continuous_id

theorem original_ray_L2_primitive_continuous (a b : ℝ) :
    Continuous (fun v : RayState => ∫ y in a..b, v y) := by
  by_cases H : a≤b
  · simp only [intervalIntegral.integral_of_le H]
    exact original_ray_L2_setPrimitive_continuous a b
  · have W : (fun v : RayState => ∫ y in a..b, v y) =
        fun v : RayState => -(∫ y in b..a, v y) :=
      funext (fun _ => intervalIntegral.integral_symm _ _)
    rw [W]
    simp only [intervalIntegral.integral_of_le (le_of_not_ge H)]
    exact (original_ray_L2_setPrimitive_continuous b a).neg

theorem original_radial_energy_graph_has_AC_limit
    (h : ℕ → ℝ → ℂ) (v g w : ℕ → RayState)
    (V G W : RayState)
    (Ft : ∀ n, ∀ a b, h n b-h n a = ∫ t in a..b, v n t)
    (Hr : ∀ n, g n =ᵐ[volume] radialHalfDensityEnergy (h n))
    (Wr : ∀ n, w n =ᵐ[volume] fun t => (Real.exp t:ℝ) • g n t)
    (hG : Tendsto g atTop (𝓝 G)) (hV : Tendsto v atTop (𝓝 V))
    (hW : Tendsto w atTop (𝓝 W)) :
    ∃ k : ℝ→ℂ, RadialHarmonicForm k V ∧
      G =ᵐ[volume] radialHalfDensityEnergy k ∧
      W =ᵐ[volume] (fun t => (Real.exp t:ℝ) • radialHalfDensityEnergy k t) := by
  obtain ⟨s, sm, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
  obtain ⟨r, rm, hr⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hW.comp sm.tendsto_atTop)).exists_seq_tendsto_ae
  let n := s ∘ r
  have Gc : ∀ᵐ t ∂volume, Tendsto (fun i => g (n i) t) atTop (𝓝 (G t)) :=
    hs.mono fun t h₀ => h₀.comp rm.tendsto_atTop
  have Wc : ∀ᵐ t ∂volume, Tendsto (fun i => w (n i) t) atTop (𝓝 (W t)) := hr
  have Hreads : ∀ᵐ t ∂volume, ∀ j, g j t = radialHalfDensityEnergy (h j) t := ae_all_iff.2 Hr
  have Wreads : ∀ᵐ t ∂volume, ∀ j, w j t = (Real.exp t:ℝ) • g j t := ae_all_iff.2 Wr
  obtain ⟨a, aT, aR⟩ := (Gc.and Hreads).exists
  let k : ℝ→ℂ := fun x => (Real.exp a)⁻¹ • G a + ∫ t in a..x, V t
  have Vp : ∀ a b, IntervalIntegrable V volume a b := original_ray_L2_interval_integrable V
  have kc : Continuous k := continuous_const.add (intervalIntegral.continuous_primitive Vp a)
  have Hx (x : ℝ) : Tendsto (fun i => h (n i) x) atTop (𝓝 (k x)) := by
    have A : Tendsto (fun i => (Real.exp a)⁻¹ • g (n i) a) atTop
        (𝓝 ((Real.exp a)⁻¹ • G a)) := tendsto_const_nhds.smul aT
    have B : Tendsto (fun i => ∫ t in a..x, v (n i) t) atTop (𝓝 (∫ t in a..x, V t)) :=
      (original_ray_L2_primitive_continuous a x).continuousAt.tendsto.comp
        (hV.comp (sm.comp rm).tendsto_atTop)
    have AB := A.add B
    refine AB.congr' (Eventually.of_forall fun i => ?_)
    change (Real.exp a)⁻¹ • g (n i) a + (∫ t in a..x, v (n i) t) = h (n i) x
    rw [aR (n i),radialHalfDensityEnergy,smul_smul,inv_mul_cancel₀ (Real.exp_pos _).ne',one_smul,
      ← Ft (n i) a x,add_sub_cancel]
  have Ge : G =ᵐ[volume] radialHalfDensityEnergy k := by
    filter_upwards [Gc,Hreads] with x X R
    have H := (tendsto_const_nhds (x:=Real.exp x)).smul (Hx x)
    refine tendsto_nhds_unique X (H.congr' (Eventually.of_forall fun i => ?_))
    exact (R (n i)).symm
  have We : W =ᵐ[volume] (fun t => (Real.exp t:ℝ) • radialHalfDensityEnergy k t) := by
    filter_upwards [Gc,Wc,Wreads,Ge] with x X Y R e
    have H := (tendsto_const_nhds (x:=Real.exp x)).smul X
    rw [e] at H
    exact tendsto_nhds_unique Y (H.congr' (Eventually.of_forall fun i => (R (n i)).symm))
  refine ⟨k,⟨kc,Lp.memLp V,?_,MemLp.ae_eq We (Lp.memLp W)⟩,Ge,We⟩
  intro x y
  change ((Real.exp a)⁻¹ • G a+(∫ t in a..y,V t))-
    ((Real.exp a)⁻¹ • G a+(∫ t in a..x,V t)) = ∫ t in x..y,V t
  rw [add_sub_add_left_eq_sub,intervalIntegral.integral_interval_sub_left (Vp a y) (Vp a x)]

theorem original_closed_radial_graph_has_analytic_halfDensity
    (h : ℕ → ℝ → ℂ) (v g w : ℕ → RayState)
    (V G W : RayState)
    (Ft : ∀ n, ∀ a b, h n b-h n a = ∫ t in a..b, v n t)
    (Hr : ∀ n, g n =ᵐ[volume] radialHalfDensityEnergy (h n))
    (Wr : ∀ n, w n =ᵐ[volume] fun t => (Real.exp t:ℝ) • g n t)
    (hG : Tendsto g atTop (𝓝 G)) (hV : Tendsto v atTop (𝓝 V))
    (hW : Tendsto w atTop (𝓝 W)) :
    ∃ K : ℝ→ℂ, Continuous K ∧ G =ᵐ[volume] K ∧ PhysicalStripMoments K := by
  obtain ⟨k,F,e,_⟩ := original_radial_energy_graph_has_AC_limit h v g w V G W Ft Hr Wr hG hV hW
  exact ⟨_,Real.continuous_exp.smul F.1,e,actual_harmonic_forms_give_physical_strip _ _ F⟩

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_ray_L2_primitive_continuous
#print axioms SAQG.Causal.Section10.original_radial_energy_graph_has_AC_limit
#print axioms SAQG.Causal.Section10.original_closed_radial_graph_has_analytic_halfDensity
