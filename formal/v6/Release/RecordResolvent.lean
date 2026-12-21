import Release.SpectralMass

/-! Actual finite-energy offset of the continuum determinant (rev:profiles
and rev:prob). The incoming density ρ and the positive outgoing record
measure ν are distinct physical inputs. No relation identifying an
interacting vacuum density with either is imposed. -/
namespace SAQG.Release.RecordResolvent
open MeasureTheory Set Filter
open scoped Topology
open SpectralMass

noncomputable def recordResolvent (ν : Measure ℝ) (τ z : ℝ) : ℝ :=
  τ * (∫ t in Ioi 0, (t+z)⁻¹ ∂ν)

noncomputable def offset (ν : Measure ℝ) (η τ z : ℝ) : ℝ :=
  η^2*τ*(1-recordResolvent ν τ z)

noncomputable def finiteOffsetBound (ν : Measure ℝ) (η τ : ℝ) : ℝ :=
  η^2*τ*(1+recordResolvent ν τ 0)

theorem recordResolvent_bounds (ν : Measure ℝ) (τ z : ℝ)
    (hτ : 0 ≤ τ) (hz : 0 ≤ z)
    (hν : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) ν) :
    0 ≤ recordResolvent ν τ z ∧ recordResolvent ν τ z ≤ recordResolvent ν τ 0 := by
  have hpt : ∀ t∈Ioi (0:ℝ), 0 ≤ (t+z)⁻¹ ∧ (t+z)⁻¹ ≤ t⁻¹ := by
    intro t ht
    refine ⟨inv_nonneg.2 (add_nonneg (mem_Ioi.mp ht).le hz), ?_⟩
    exact inv_anti₀ ht (le_add_of_nonneg_right hz)
  let μ : Measure ℝ := ν.restrict (Ioi 0)
  have hi : Integrable (fun t : ℝ => t⁻¹) μ := hν
  have hnew : Integrable (fun t : ℝ => (t+z)⁻¹) μ := by
    refine hi.mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall ?_)
    intro t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hpt t ht).1] using (hpt t ht).2
  unfold recordResolvent
  simp only [add_zero]
  refine ⟨mul_nonneg hτ ?_, mul_le_mul_of_nonneg_left ?_ hτ⟩
  · exact integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => (hpt t ht).1))
  · exact integral_mono_ae hnew hi ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => (hpt t ht).2))

theorem offset_is_bounded (ν : Measure ℝ) (η τ z : ℝ) (hτ : 0 ≤ τ)
    (hz : 0 ≤ z) (hν : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) ν) :
    |offset ν η τ z| ≤ finiteOffsetBound ν η τ := by
  obtain ⟨hA0, hA⟩ := recordResolvent_bounds ν τ z hτ hz hν
  have hp := mul_nonneg (sq_nonneg η) hτ
  unfold offset finiteOffsetBound
  rw [abs_mul, abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_left _ hp
  exact (abs_sub_le (1:ℝ) 0 _).trans (by rw [sub_zero, zero_sub, abs_neg, abs_one, abs_of_nonneg hA0]; linarith)

/-- End-to-end radial divergence for the prescribed canonical comparison,
now with Tη from its two physical measures, including the exact inverse
moment of the positive record measure. No ad hoc remainder or choice of
cutoff appears in its conclusion. -/
theorem canonical_two_measure_vacuum (ν : Measure ℝ) (ρ c K : ℝ → ℝ)
    (m F χ C₀ cInf M_rescaled η τ q : ℝ)
    (hm : 0 < m) (hF : 0 < F) (hχ : 0 < χ) (hκ : 0 < 1-χ*B₀ ρ)
    (hcInf : 0 < cInf) (hC₀ : C₀ ≠ 0)
    (hmρ : Measurable ρ) (hρ : ∀ s≥0, 0 ≤ ρ s)
    (hρI : IntegrableOn ρ (Ici 0))
    (hcM : Measurable c) (hKM : Measurable K)
    (hK : Tendsto (fun t : ℝ => K (m*Real.exp t)/t) atTop (𝓝 C₀))
    (hc : Tendsto c atTop (𝓝 cInf))
    (hbound : ∀ t>0, |Vacuum.profileCoefficient c K m F t| ≤ M_rescaled)
    (hTail : ∀ s>m, ρ s = c s*(K s/(F*s))^2)
    (hτ : 0 ≤ τ) (hν : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) ν)
    (hq : 0 ≤ q) :
    let D := fun z : ℝ => (1+(offset ν η τ z-χ*z)*V ρ z)/(1-χ*B₀ ρ)
    ¬ IntegrableOn (fun z : ℝ => z*Real.log (D z)) (Ioi q) := by
  intro D hInt
  let δ := fun L : ℝ => offset ν η τ (m*Real.exp L)
  have hb : ∀ᶠ L in atTop, |δ L| ≤ finiteOffsetBound ν η τ :=
    Eventually.of_forall fun L => offset_is_bounded ν η τ _ hτ (by positivity) hν
  apply continuum_vacuum_divergence c K δ m F χ C₀ cInf M_rescaled _ q
    hm hF hχ hκ hcInf hC₀ hmρ hρ hρI hcM hKM hK hc hbound hb hTail
  refine hInt.congr_fun ?_ measurableSet_Ioi
  intro z hz
  have hz0 : 0 < z := hq.trans_lt hz
  dsimp [δ, D]
  rw [Real.exp_log (div_pos hz0 hm), mul_div_cancel₀ z hm.ne']
  ring_nf

#print axioms recordResolvent_bounds
#print axioms offset_is_bounded
#print axioms canonical_two_measure_vacuum
end SAQG.Release.RecordResolvent
