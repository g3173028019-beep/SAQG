import Dynamics.Guide
import Dynamics.FractionsJacobiMeasure

/-! §19 residual support: keep the actual §6 Stieltjes atom and
push the normalized residual law through the literal experimental
design transformation. This does not alter the guide's static law. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory SAQG.Full.Dynamics
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def guideAtomWeight (P : Support ℝ) : ℝ := (guideMom P 0 2/(guideMom P 0 1)^2)⁻¹

def guideResidual (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) : Measure ℝ :=
  let ν := (guideCDF P δ hδ hg).measure
  let R := ν.restrict (Ioi (guideF P 0))
  (R univ)⁻¹ • R

def guideTransformedResidual (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) (cStar : ℝ) : Measure ℝ :=
  (guideResidual P δ hδ hg).map (fun y => (guideF P 0+cStar)/(y+cStar))

theorem actual_guide_residual_rank_mass (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) (hp : guideAtomWeight P<1) :
    IsProbabilityMeasure (guideResidual P δ hδ hg) := by
  let ν := (guideCDF P δ hδ hg).measure
  let y₀ := guideF P 0
  let R := ν.restrict (Ioi y₀)
  have hν : ν univ=1 := guide_measure_unit P δ hδ hg
  have hA : ν {y₀}=ENNReal.ofReal (guideAtomWeight P) := guide_measure_edge_atom P δ hδ hg
  have hB : ν (Iio y₀)=0 := guide_measure_open_below P δ hδ hg
  have hC : ν (Ici y₀)=1 := by
    rw [←compl_Iio,measure_compl measurableSet_Iio (by rw [hB]; simp),hB,hν,tsub_zero]
  have hE : ({y₀}:Set ℝ)∪Ioi y₀=Ici y₀ := by
    ext x
    simp only [mem_union,mem_singleton_iff,mem_Ioi,mem_Ici]
    constructor
    · rintro (rfl|hx); exact le_rfl; exact hx.le
    · intro hx
      rcases eq_or_lt_of_le hx with hf|hf
      · exact Or.inl hf.symm
      · exact Or.inr hf
  have hd : Disjoint ({y₀}:Set ℝ) (Ioi y₀) := by simp
  have hSum : ENNReal.ofReal (guideAtomWeight P)+R univ=1 := by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,←hA,←measure_union hd measurableSet_Ioi,hE,hC]
  have hR0 : R univ≠0 := by
    intro he
    rw [he,add_zero] at hSum
    exact (ne_of_lt ((ENNReal.ofReal_lt_one).2 hp)) hSum
  have hRT : R univ≠⊤ := by
    have H : R univ≤ν univ := by
      unfold R
      rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
      exact measure_mono (subset_univ _)
    rw [hν] at H
    exact (H.trans_lt ENNReal.one_lt_top).ne
  refine ⟨?_⟩
  change ((R univ)⁻¹ • R) univ=1
  rw [smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hR0 hRT]

theorem actual_guide_transformed_support (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) (cStar : ℝ) (hD : 0<guideF P 0+cStar) :
    ∀ᵐ t ∂guideTransformedResidual P δ hδ hg cStar,t∈Ioo (0:ℝ) 1 := by
  let ν := (guideCDF P δ hδ hg).measure
  let y₀ := guideF P 0
  let R := ν.restrict (Ioi y₀)
  let c := R univ
  let T := fun y : ℝ => (y₀+cStar)/(y+cStar)
  have hT : Measurable T := measurable_const.div (measurable_id.add_const _)
  change ∀ᵐ t ∂((c⁻¹ • R).map T),t∈Ioo (0:ℝ) 1
  refine (ae_map_iff hT.aemeasurable (p:=fun t => t∈Ioo (0:ℝ) 1) measurableSet_Ioo).2 ?_
  have hR : ∀ᵐ y ∂R,y∈Ioi y₀ := ae_restrict_mem measurableSet_Ioi
  exact (Measure.ae_smul_measure hR c⁻¹).mono (fun y hy => by
    have hP : y₀+cStar<y+cStar := by linarith only [mem_Ioi.mp hy]
    have hyp : 0<y+cStar := hD.trans hP
    exact ⟨div_pos hD hyp,(div_lt_one₀ hyp).2 hP⟩)

theorem actual_guide_transformed_probability (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) (cStar : ℝ) (hp : guideAtomWeight P<1) :
    IsProbabilityMeasure (guideTransformedResidual P δ hδ hg cStar) := by
  have hR := actual_guide_residual_rank_mass P δ hδ hg hp
  let T := fun y : ℝ => (guideF P 0+cStar)/(y+cStar)
  have hT : Measurable T := measurable_const.div (measurable_id.add_const _)
  refine ⟨?_⟩
  change ((guideResidual P δ hδ hg).map T) univ=1
  rw [Measure.map_apply hT MeasurableSet.univ,preimage_univ]
  exact hR.measure_univ

theorem actual_transformed_resolvent_identity (y₀ y cStar c : ℝ)
    (hD : 0<y₀+cStar) (hy : y₀<y) (hc : 0<y₀+c) :
    let D := y₀+cStar
    let t := D/(y+cStar)
    let q := (cStar-c)/D
    (y+c)⁻¹=(1/D)*(t/(1-q*t)) := by
  intro D t q
  have hy' : 0<y+cStar := by linarith
  have hc' : 0<y+c := by linarith
  have he : 1-q*t=(y+c)/(y+cStar) := by
    dsimp only [q,t,D]
    field_simp [hD.ne',hy'.ne']
    ring
  rw [he]
  dsimp only [t,D]
  field_simp [hD.ne',hy'.ne',hc'.ne']

theorem transformed_resolvent_moment_series (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (support : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1)
    (q : ℝ) (hq₀ : 0≤q) (hq₁ : q<1) :
    (∫ t,t/(1-q*t) ∂μ)=∑' j : ℕ,q^j*transformedMoment μ (j+1) := by
  let F := fun (j : ℕ) (t : ℝ) => q^j*t^(j+1)
  have hI (j : ℕ) : Integrable (F j) μ := by
    have hC : Continuous (F j) := continuous_const.mul (continuous_id.pow (j+1))
    have hI := hC.continuousOn.integrableOn_compact (μ:=μ) (isCompact_Icc (a:=(0:ℝ)) (b:=1))
    unfold IntegrableOn at hI
    rw [Measure.restrict_eq_self_of_ae_mem support] at hI
    exact hI
  have hbd (j : ℕ) : (∫ t,‖F j t‖ ∂μ)≤q^j := by
    have h := integral_mono_ae (hI j).norm (integrable_const (q^j))
      (support.mono (fun t ht => by
        change |q^j*t^(j+1)|≤q^j
        rw [abs_of_nonneg (by positivity [ht.1])]
        exact mul_le_of_le_one_right (pow_nonneg hq₀ _) (pow_le_one₀ ht.1 ht.2)))
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hs : Summable (fun j => ∫ t,‖F j t‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun j => integral_nonneg (fun _ => norm_nonneg _))
      hbd (summable_geometric_of_lt_one hq₀ hq₁)
  have he : (fun t => (∑' j : ℕ,F j t)) =ᵐ[μ] (fun t => t/(1-q*t)) := by
    filter_upwards [support] with t ht
    have hqt₀ : 0≤q*t := mul_nonneg hq₀ ht.1
    have hqt₁ : q*t<1 := (mul_le_of_le_one_right hq₀ ht.2).trans_lt hq₁
    have e (j : ℕ) : F j t=t*(q*t)^j := by unfold F; rw [pow_succ,mul_pow]; ring
    simp_rw [e,tsum_mul_left,tsum_geometric_of_lt_one hqt₀ hqt₁,div_eq_mul_inv]
  rw [←integral_congr_ae he,←integral_tsum_of_summable_integral_norm hI hs]
  apply tsum_congr
  intro j
  exact integral_const_mul _ _

theorem measured_support_cutoff_original_prefactor {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (A : MeasuredJacobi μ) (support : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1) (R : ℕ) (hR : 0<R)
    (y₀ x c cStar : ℝ) (hw : 0<y₀+x) (hx : x≤c) (hc : c≤cStar) :
    let D := y₀+cStar
    let q := (cStar-c)/D
    let ζ₀ := (cStar-x)/D
    let error :=
      (1/D)*(∫ t,t/(1-q*t) ∂μ)-
      (1/D)*(∑' j : ℕ,q^j*compressedMoment A.J R hR (j+1))
    0≤error ∧ error≤ζ₀^(2*R-1)/(y₀+x) := by
  intro D q ζ₀ error
  have hD : 0<D := by dsimp only [D]; linarith
  have hq : 0≤q := div_nonneg (sub_nonneg.mpr hc) hD.le
  have hz : q≤ζ₀ := div_le_div_of_nonneg_right (by linarith) hD.le
  have hz' : ζ₀<1 := (div_lt_one₀ hD).2 (by dsimp only [D]; linarith)
  have hq' : q<1 := hz.trans_lt hz'
  have H := A.physical_support_cutoff_tail support R hR q hq hq'
  have hval := transformed_resolvent_moment_series μ support q hq hq'
  have e : error=(1/D)*
      ((∑' j : ℕ,q^j*transformedMoment μ (j+1))-
        (∑' j : ℕ,q^j*compressedMoment A.J R hR (j+1))) := by
    dsimp only [error]
    rw [hval,mul_sub]
  have hd : D*(1-q)=y₀+c := by
    change D*(1-(cStar-c)/D)=_
    have hMul : D*((cStar-c)/D)=cStar-c := by
      rw [←mul_div_assoc,mul_div_cancel_left₀ (cStar-c) hD.ne']
    rw [mul_sub,mul_one,hMul]
    dsimp only [D]
    ring
  rw [e]
  refine ⟨mul_nonneg (by positivity) H.1,?_⟩
  calc
    _≤(1/D)*(q^(2*R-1)/(1-q)) := mul_le_mul_of_nonneg_left H.2 (by positivity)
    _=q^(2*R-1)/(D*(1-q)) := by
      field_simp [hD.ne',(sub_pos.mpr hq').ne']
    _=q^(2*R-1)/(y₀+c) := by rw [hd]
    _≤q^(2*R-1)/(y₀+x) := div_le_div_of_nonneg_left (pow_nonneg hq _) hw (by linarith)
    _≤ζ₀^(2*R-1)/(y₀+x) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hq hz _) hw.le

#print axioms actual_guide_residual_rank_mass
#print axioms actual_guide_transformed_support
#print axioms actual_guide_transformed_probability
#print axioms actual_transformed_resolvent_identity
#print axioms transformed_resolvent_moment_series
#print axioms measured_support_cutoff_original_prefactor
end
end SAQG.Full.Dynamics.Fractions
