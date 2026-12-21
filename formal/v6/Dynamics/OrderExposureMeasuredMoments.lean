import Dynamics.OrderExposureCDFMoments
import Dynamics.OrderExposure

/-! The physical pole/pair and measured moving compliance coefficients
after integrating the literal rectangular load exposure. The nonnegative
extension outside its physical support has no effect on any integral. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped Nat
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rectanglePhysicalLoad (x : ℝ) (q : ℝ×ℝ) : Set.Ici (0:ℝ) :=
  ⟨max 0 (x+q.1+q.2),by
    change (0:ℝ)≤max 0 (x+q.1+q.2)
    exact le_max_left _ _⟩

theorem rectanglePhysicalLoad_ae (x a b : ℝ) (hx : 0≤x) :
    ∀ᵐ q ∂exposureMeasure a b, (rectanglePhysicalLoad x q : ℝ)=x+q.1+q.2 := by
  filter_upwards [exposure_support_inner a b] with q hq
  change max 0 (x+q.1+q.2)=x+q.1+q.2
  have hc : 0≤x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
  exact max_eq_right hc

def actualFixedPairCoefficient (S : SpectralPort ι) (c : Set.Ici (0:ℝ)) (n : ℕ) : ℝ :=
  pairTimeMoment (loadedPort S c c.property) n/(n)!

def actualFixedPoleCoefficient (S : SpectralPort ι) (c : Set.Ici (0:ℝ)) (n : ℕ) : ℝ :=
  poleTimeMoment (loadedPort S c c.property) n/(n)!

def actualPairExposureCoefficient (S : SpectralPort ι) (x a b : ℝ) (n : ℕ) : ℝ :=
  ∫ q, actualFixedPairCoefficient S (rectanglePhysicalLoad x q) n ∂exposureMeasure a b

def actualPoleExposureCoefficient (S : SpectralPort ι) (x a b : ℝ) (n : ℕ) : ℝ :=
  ∫ q, actualFixedPoleCoefficient S (rectanglePhysicalLoad x q) n ∂exposureMeasure a b

theorem actual_fixed_pair_pole_series (S : SpectralPort ι) (d z : ℝ)
    (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (hz : z ∈ Ico (0:ℝ) d)
    (c : Set.Ici (0:ℝ)) :
    HasSum (fun n => (-z)^n*actualFixedPairCoefficient S c n)
      ((loadedFixedMeasure S c d c.property hd hg).response z) ∧
    HasSum (fun n => (-z)^n*actualFixedPoleCoefficient S c n)
      (actualPoleRadial S c z) := by
  have hZ : |z|<d := by rw [abs_of_nonneg hz.1]; exact hz.2
  have H := actualPair_pole_power_series (loadedPort S c c.property) d z hd hZ
    (loaded_gap S c d c.property hg)
  rw [actualPairTime_eq_loaded S c d z c.property hd hz.1 hg,
    ← actualPoleRadial_eq_time S c d z c.property hd hz.1 hg] at H
  constructor
  · convert H.1 using 1
    funext n
    unfold actualFixedPairCoefficient
    ring
  · convert H.2 using 1
    funext n
    unfold actualFixedPoleCoefficient
    ring

private def planePairAtContact (S : SpectralPort ι) (z c : ℝ) : ℝ :=
  Real.pi⁻¹ * (∫ k : ℝ×ℝ, pairBody S.dynamics 0 (Real.sqrt z) ((c,0),k))

set_option maxHeartbeats 1800000 in
private theorem planePairAtContact_measurable (S : SpectralPort ι) (z : ℝ) :
    Measurable (planePairAtContact S z) := by
  let f := pairBody S.dynamics 0 (Real.sqrt z)
  let μ : Measure (ℝ×ℝ) := volume
  have hM := measurable_compressed S.dynamics
  have hf : Measurable f := by unfold f pairBody magSq; fun_prop
  have H : Measurable (fun q : ℝ×ℝ => ∫ k : ℝ×ℝ, f (q,k) ∂μ) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  have h : Measurable (fun c : ℝ => ((c,0) : ℝ×ℝ)) := measurable_id.prodMk measurable_const
  change Measurable (fun c : ℝ => Real.pi⁻¹*(∫ k : ℝ×ℝ, f ((c,0),k) ∂μ))
  exact (H.comp h).const_mul Real.pi⁻¹

private theorem planePairAtContact_eq (S : SpectralPort ι) (d z c : ℝ)
    (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (hz : 0≤z) (hc : 0≤c) :
    planePairAtContact S z c = (loadedFixedMeasure S c d hc hd hg).response z := by
  have H := loadedFixed_euclidean_shear S c d (Real.sqrt z) hc hd hg
  rw [Real.sq_sqrt hz] at H
  unfold planePairAtContact pairBody
  simp only [zero_add,add_zero]
  rw [H,← mul_assoc,inv_mul_cancel₀ Real.pi_ne_zero,one_mul]

private theorem measured_pole_field_measurable (S : SpectralPort ι) (z : ℝ) :
    Measurable (fun c : Set.Ici (0:ℝ) => actualPoleRadial S c z) := by
  simpa only [Function.comp_def,zero_add,add_zero] using
    (poleExposure_measurable S 0 z).comp (measurable_subtypeVal.prodMk
      (show Measurable (fun _ : Ici (0:ℝ) => (0:ℝ)) from measurable_const))

private theorem rectanglePhysicalLoad_measurable (x : ℝ) : Measurable (rectanglePhysicalLoad x) := by
  unfold rectanglePhysicalLoad
  exact (show Measurable (fun q : ℝ×ℝ => max 0 (x+q.1+q.2)) by fun_prop).subtype_mk

theorem actual_fixed_pair_pole_coefficients_measurable (S : SpectralPort ι) (d : ℝ)
    (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (n : ℕ) :
    Measurable (fun c => actualFixedPairCoefficient S c n) ∧
      Measurable (fun c => actualFixedPoleCoefficient S c n) := by
  have h (c : Ici (0:ℝ)) (j : ℕ) := actual_time_coefficients_uniform
    (loadedPort S c c.property) d hd (loaded_gap S c d c.property hg) j
  have hd' : 0<d/2 := half_pos hd
  constructor
  · refine positive_series_coefficients_measurable (actualFixedPairCoefficient S)
      (fun z (c : Ici (0:ℝ)) => planePairAtContact S z c)
      (d/2) (d/2)⁻¹ d hd' (inv_nonneg.2 hd'.le) hd
      (fun c j => (h c j).1)
      (fun z _ => (planePairAtContact_measurable S z).comp measurable_subtypeVal) ?_ n
    intro z hz c
    rw [planePairAtContact_eq S d z c hd hg hz.1.le c.property]
    exact (actual_fixed_pair_pole_series S d z hd hg ⟨hz.1.le,hz.2⟩ c).1
  · exact positive_series_coefficients_measurable (actualFixedPoleCoefficient S)
      (fun z c => actualPoleRadial S c z)
      (d/2) (d/2)⁻¹ d hd' (inv_nonneg.2 hd'.le) hd
      (fun c j => (h c j).2)
      (fun z _ => measured_pole_field_measurable S z)
      (fun z hz c => (actual_fixed_pair_pole_series S d z hd hg ⟨hz.1.le,hz.2⟩ c).2) n

theorem actual_fixed_nu_pair_pole_coefficients_strict (S : SpectralPort ι)
    (d : ℝ) (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (hs : baseVisibleSpread S)
    (c : Ici (0:ℝ)) (n : ℕ) (hn : n≠0) :
    actualNuCDFFixedCoefficient S d hd hg c n < actualFixedPairCoefficient S c n ∧
      actualFixedPairCoefficient S c n < actualFixedPoleCoefficient S c n := by
  have hR := schurGuideR_positive S (min d 1) (lt_min hd one_pos) (min_le_right _ _)
    (fun i => (min_le_left _ _).trans (hg i))
  let μ := measuredCommonMeasure S hR hs c
  let A := fun j : ℕ => (∫ r, (measuredResolvedEffectiveTime r)^j ∂μ)/(j)!
  let B := fun j : ℕ => (∫ r, (measuredComplianceEffectiveTime r)^j ∂μ)/(j)!
  obtain ⟨e,he,hS⟩ := actual_pair_nu_series_at_same_gap S hR hs c d c.property hd hg
  have hU (z : ℝ) (hz : z∈Ioo (0:ℝ) (min e d)) :
      HasSum (fun j => (-z)^j*A j) ((loadedFixedMeasure S c d c.property hd hg).response z) ∧
      HasSum (fun j => (-z)^j*B j) (literalComplianceRadial S.dynamics c z) := by
    have H := hS z ⟨hz.1.le,hz.2.trans_le (min_le_left _ _)⟩
    rcases H with ⟨hA,hB⟩
    constructor
    · convert hA using 1
      funext j
      unfold A μ
      ring
    · convert hB using 1
      funext j
      unfold B μ
      ring
  have hP : A=actualFixedPairCoefficient S c :=
    positive_series_coefficients_unique A _ _ _ (lt_min he hd)
      (fun z hz => (hU z hz).1) (fun z hz =>
        (actual_fixed_pair_pole_series S d z hd hg ⟨hz.1.le,hz.2.trans_le (min_le_right _ _)⟩ c).1)
  have hN : B=actualNuCDFFixedCoefficient S d hd hg c :=
    positive_series_coefficients_unique B _ _ _ (lt_min he hd)
      (fun z hz => (hU z hz).2) (fun z hz =>
        actualNuCDFFixedCoefficient_series S d hd hg c z c.property ⟨hz.1.le,hz.2.trans_le (min_le_right _ _)⟩)
  constructor
  · rw [← hP,← hN]
    exact actual_midpoint_positive_coefficient_order S hR hs c n c.property hn
  · unfold actualFixedPairCoefficient actualFixedPoleCoefficient
    exact div_lt_div_of_pos_right (actualLoadedPolePair_moment_strict S c d n c.property hd hn hg hs)
      (by exact_mod_cast Nat.factorial_pos n)

private theorem strict_integral_ae {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (hμ : μ≠0) (f g : E→ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ q ∂μ, f q<g q) : (∫ q, f q ∂μ) < ∫ q, g q ∂μ := by
  have hs : Function.support (fun q => g q-f q) =ᵐ[μ] univ :=
    h.mono (fun _ h=> by simp [Function.mem_support,(sub_pos.2 h).ne'])
  have H := (integral_pos_iff_support_of_nonneg_ae
    (h.mono (fun _ h=>(sub_pos.2 h).le)) (hg.sub hf)).2
    (by rw [measure_congr hs]; exact Measure.measure_univ_pos.2 hμ)
  rwa [integral_sub hg hf,sub_pos] at H

theorem actual_exposure_nu_pair_pole_coefficients_strict (S : SpectralPort ι)
    (d x a b : ℝ) (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (hs : baseVisibleSpread S)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (n : ℕ) (hn : n≠0) :
    actualNuCDFExposureCoefficient S d hd hg x a b n < actualPairExposureCoefficient S x a b n ∧
      actualPairExposureCoefficient S x a b n < actualPoleExposureCoefficient S x a b n := by
  let μ := exposureMeasure a b
  letI : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  let P := fun q => actualFixedPairCoefficient S (rectanglePhysicalLoad x q) n
  let Q := fun q => actualFixedPoleCoefficient S (rectanglePhysicalLoad x q) n
  let N := fun q : ℝ×ℝ => actualNuCDFFixedCoefficient S d hd hg (x+q.1+q.2) n
  let B := (d/2)⁻¹/(d/2)^n
  have hB (q : ℝ×ℝ) := actual_time_coefficients_uniform
    (loadedPort S (rectanglePhysicalLoad x q) (rectanglePhysicalLoad x q).property) d hd
    (loaded_gap S _ d (rectanglePhysicalLoad x q).property hg) n
  have hM := actual_fixed_pair_pole_coefficients_measurable S d hd hg n
  have hL := rectanglePhysicalLoad_measurable x
  have hp : Integrable P μ := (integrable_const B).mono' (hM.1.comp hL).aestronglyMeasurable
    (Eventually.of_forall fun q => by
      have h₀ : 0≤P q := (hB q).1.1
      rw [Real.norm_of_nonneg h₀]
      exact (hB q).1.2)
  have hq : Integrable Q μ := (integrable_const B).mono' (hM.2.comp hL).aestronglyMeasurable
    (Eventually.of_forall fun q => by
      have h₀ : 0≤Q q := (hB q).2.1
      rw [Real.norm_of_nonneg h₀]
      exact (hB q).2.2)
  have hN : Integrable N μ := actualNuCDFFixedCoefficient_integrable S d hd hg x a b hx n
  have hOrd : ∀ᵐ q ∂μ, N q<P q ∧ P q<Q q := by
    filter_upwards [rectanglePhysicalLoad_ae x a b hx] with q hq
    have H := actual_fixed_nu_pair_pole_coefficients_strict S d hd hg hs (rectanglePhysicalLoad x q) n hn
    rwa [hq] at H
  have hμ := physicalExposureMeasure_ne_zero a b ha hb
  rw [← actualNuCDFExposureCoefficient_eq_integral S d hd hg x a b hx n]
  exact ⟨strict_integral_ae μ hμ N P hN hp (hOrd.mono (fun _ h=>h.1)),
    strict_integral_ae μ hμ P Q hp hq (hOrd.mono (fun _ h=>h.2))⟩

theorem actual_exposure_nu_pair_pole_series (S : SpectralPort ι) (d x a b z : ℝ)
    (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (hx : 0≤x) (hz : z ∈ Ico (0:ℝ) (d/2)) :
    HasSum (fun n => (-z)^n*actualPairExposureCoefficient S x a b n)
      (∫ q, loadedExposureResponse S x d z hd hg q ∂exposureMeasure a b) ∧
    HasSum (fun n => (-z)^n*actualPoleExposureCoefficient S x a b n)
      (∫ q, actualPoleRadial S (x+q.1+q.2) z ∂exposureMeasure a b) ∧
    HasSum (fun n => (-z)^n*actualNuCDFExposureCoefficient S d hd hg x a b n)
      (∫ q, literalComplianceRadial S.dynamics (x+q.1+q.2) z ∂exposureMeasure a b) := by
  let μ := exposureMeasure a b
  letI : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  let P := fun q => actualFixedPairCoefficient S (rectanglePhysicalLoad x q)
  let Q := fun q => actualFixedPoleCoefficient S (rectanglePhysicalLoad x q)
  let N := fun q : ℝ×ℝ => actualNuCDFFixedCoefficient S d hd hg (x+q.1+q.2)
  let p := fun z => loadedExposureResponse S x d z hd hg
  let q := fun z (w : ℝ×ℝ) => actualPoleRadial S (x+w.1+w.2) z
  let v := fun z (w : ℝ×ℝ) => literalComplianceRadial S.dynamics (x+w.1+w.2) z
  have hd' : 0<d/2 := half_pos hd
  have hz' : |z|<d/2 := by rw [abs_of_nonneg hz.1]; exact hz.2
  have hzD : z∈Ico (0:ℝ) d := ⟨hz.1,by linarith [hz.2]⟩
  have hBound (w : ℝ×ℝ) (n : ℕ) := actual_time_coefficients_uniform
    (loadedPort S (rectanglePhysicalLoad x w) (rectanglePhysicalLoad x w).property) d hd
    (loaded_gap S _ d (rectanglePhysicalLoad x w).property hg) n
  have hM (n : ℕ) := actual_fixed_pair_pole_coefficients_measurable S d hd hg n
  have hL := rectanglePhysicalLoad_measurable x
  have hSeries : ∀ᵐ w ∂μ, HasSum (fun n => (-z)^n*P w n) (p z w) ∧
      HasSum (fun n => (-z)^n*Q w n) (q z w) ∧
      HasSum (fun n => (-z)^n*N w n) (v z w) := by
    filter_upwards [rectanglePhysicalLoad_ae x a b hx] with w hw
    have H := actual_fixed_pair_pole_series S d z hd hg hzD (rectanglePhysicalLoad x w)
    have hL : 0≤x+w.1+w.2 := hw ▸ (rectanglePhysicalLoad x w).property
    have he : loadedExposureResponse S x d z hd hg w =
        (loadedFixedMeasure S (rectanglePhysicalLoad x w) d (rectanglePhysicalLoad x w).property hd hg).response z := by
      unfold loadedExposureResponse
      rw [dite_eq_left hL]
      have he' : (⟨x+w.1+w.2,hL⟩ : Ici (0:ℝ)) = rectanglePhysicalLoad x w := Subtype.ext hw.symm
      change (fun c : Ici (0:ℝ) => (loadedFixedMeasure S c d c.property hd hg).response z)
        ⟨x+w.1+w.2,hL⟩ = _
      rw [he']
    refine ⟨?_,?_,actualNuCDFFixedCoefficient_series S d hd hg _ z hL hzD⟩
    · change HasSum (fun n => (-z)^n*P w n) (loadedExposureResponse S x d z hd hg w)
      rw [he]
      exact H.1
    · have E := H.2
      rw [hw] at E
      exact E
  have hN (n : ℕ) : Measurable (fun w => N w n) := by
    let ν := (guideCDF S.dynamics d hd (S.dynamics_gap d hg)).measure
    letI : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics d hd (S.dynamics_gap d hg)⟩
    let f := fun w : (ℝ×ℝ)×ℝ => (((x+w.1.1+w.1.2+w.2)^(n+1)))⁻¹
    have hf : Measurable f := by unfold f; fun_prop
    exact (hf.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable.const_mul _
  have hNB : ∀ᵐ w ∂μ, ∀ n, 0≤N w n ∧ N w n≤d⁻¹/d^n := by
    filter_upwards [exposure_support_inner a b] with w hw
    exact fun n => actualNuCDFFixedCoefficient_uniform S d hd hg _ (by linarith [hw.1.1,hw.2.1]) n
  refine ⟨?_,?_,?_⟩
  · exact integrate_uniform_positive_series μ P p (d/2) (d/2)⁻¹ z hd' (inv_nonneg.2 hd'.le) hz'
      (fun n => (hM n).1.comp hL) (Eventually.of_forall fun w n=>(hBound w n).1)
      (hSeries.mono (fun _ h=>h.1))
  · exact integrate_uniform_positive_series μ Q q (d/2) (d/2)⁻¹ z hd' (inv_nonneg.2 hd'.le) hz'
      (fun n => (hM n).2.comp hL) (Eventually.of_forall fun w n=>(hBound w n).2)
      (hSeries.mono (fun _ h=>h.2.1))
  · have H := integrate_uniform_positive_series μ N v d d⁻¹ z hd (inv_nonneg.2 hd.le)
      (hz'.trans (by linarith)) hN hNB (hSeries.mono (fun _ h=>h.2.2))
    simpa only [N,μ,actualNuCDFExposureCoefficient_eq_integral S d hd hg x a b hx] using H

#print axioms actual_fixed_pair_pole_coefficients_measurable
#print axioms actual_fixed_nu_pair_pole_coefficients_strict
#print axioms actual_exposure_nu_pair_pole_coefficients_strict
#print axioms actual_exposure_nu_pair_pole_series
end SAQG.Full.Dynamics
