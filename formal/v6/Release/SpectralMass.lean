import Release.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Exact continuum spectral moments underlying rev:massform and the UV trace.
This removes the bounded-remainder premise of Trace for nonnegative L¹ spectral
densities, when the record-side expression tends to the given resolved shift.
-/
namespace SAQG.Release.SpectralMass
open MeasureTheory Set Filter
open scoped Topology

noncomputable def B₀ (ρ : ℝ → ℝ) : ℝ := ∫ s in Ici 0, ρ s
noncomputable def V (ρ : ℝ → ℝ) (z : ℝ) : ℝ := ∫ s in Ici 0, ρ s/(s+z)
noncomputable def cutDensity (ρ : ℝ → ℝ) (z s : ℝ) : ℝ := s*z/(s+z)*ρ s
noncomputable def lowCut (ρ : ℝ → ℝ) (m z : ℝ) : ℝ :=
  ∫ s in Icc 0 m, cutDensity ρ z s
noncomputable def highCut (ρ : ℝ → ℝ) (m z : ℝ) : ℝ :=
  ∫ s in Ioi m, cutDensity ρ z s

variable {ρ : ℝ → ℝ}

theorem cutDensity_nonneg (hρ : ∀ s≥0, 0 ≤ ρ s) (z s : ℝ) (hz : 0 < z) (hs : 0 ≤ s) :
    0 ≤ cutDensity ρ z s := by
  unfold cutDensity
  exact mul_nonneg (div_nonneg (mul_nonneg hs hz.le) (by linarith)) (hρ s hs)

theorem cutDensity_le_z (hρ : ∀ s≥0, 0 ≤ ρ s) (z s : ℝ) (hz : 0 < z) (hs : 0 ≤ s) :
    cutDensity ρ z s ≤ z*ρ s := by
  unfold cutDensity
  apply mul_le_mul_of_nonneg_right _ (hρ s hs)
  exact (div_le_iff₀ (by linarith)).2 (by nlinarith)

theorem low_cutDensity_le_m (hρ : ∀ s≥0, 0 ≤ ρ s) (m z s : ℝ)
    (hz : 0 < z) (hs : s ∈ Icc 0 m) : cutDensity ρ z s ≤ m*ρ s := by
  unfold cutDensity
  apply mul_le_mul_of_nonneg_right _ (hρ s hs.1)
  have hh : (0:ℝ) ≤ m := hs.1.trans hs.2
  have hA := mul_nonneg hh hs.1
  have hB := mul_nonneg (sub_nonneg.2 hs.2) hz.le
  exact (div_le_iff₀ (by linarith [hs.1])).2 (by nlinarith)

theorem cutDensity_integrable (hmρ : Measurable ρ) (hρ : ∀ s≥0, 0 ≤ ρ s)
    (hρI : IntegrableOn ρ (Ici 0)) (z : ℝ) (hz : 0 < z) :
    IntegrableOn (cutDensity ρ z) (Ici 0) := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  have ht : Integrable (fun s => z*ρ s) μ := hρI.const_mul _
  apply ht.mono'
  · exact (show Measurable (cutDensity ρ z) from by unfold cutDensity; fun_prop).aestronglyMeasurable
  · exact (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun s hs => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (cutDensity_nonneg hρ z s hz hs)]
        using cutDensity_le_z hρ z s hz hs)

theorem bounded_low_part (hmρ : Measurable ρ) (hρ : ∀ s≥0, 0 ≤ ρ s)
    (hρI : IntegrableOn ρ (Ici 0)) (m z : ℝ) (hm : 0 < m) (hz : 0 < z) :
    0 ≤ lowCut ρ m z ∧ lowCut ρ m z ≤ m*B₀ ρ := by
  have hsub : Icc (0:ℝ) m ⊆ Ici 0 := fun _ hx => hx.1
  have hInt := (cutDensity_integrable hmρ hρ hρI z hz).mono_set hsub
  have hmono : (∫ s in Icc 0 m, cutDensity ρ z s) ≤ (∫ s in Icc 0 m, m*ρ s) :=
    integral_mono_ae hInt ((hρI.mono_set hsub).const_mul _)
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall
        fun s hs => low_cutDensity_le_m hρ m z s hz hs))
  have hu := setIntegral_mono_set (hρI.const_mul m)
    ((ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall
      fun s hs => mul_nonneg hm.le (hρ s hs)))
    (Eventually.of_forall hsub)
  refine ⟨?_, hmono.trans ?_⟩
  · exact integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun s hs => cutDensity_nonneg hρ z s hz hs.1))
  · simpa only [B₀, integral_const_mul] using hu

private theorem nonneg_div_density (ρ : ℝ → ℝ) (z s : ℝ) (hz : 0 < z)
    (hs : 0 ≤ s) (hρ : 0 ≤ ρ s) : 0 ≤ ρ s/(s+z) := div_nonneg hρ (by linarith)

theorem V_integrable (hmρ : Measurable ρ) (hρ : ∀ s≥0, 0 ≤ ρ s)
    (hρI : IntegrableOn ρ (Ici 0)) (z : ℝ) (hz : 0 < z) :
    IntegrableOn (fun s => ρ s/(s+z)) (Ici 0) := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  have hI : Integrable (fun s => ρ s/z) μ := hρI.div_const _
  apply hI.mono'
  · exact (show Measurable (fun s => ρ s/(s+z)) from by fun_prop).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall ?_)
    intro s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (nonneg_div_density ρ z s hz hs (hρ s hs))]
    exact div_le_div_of_nonneg_left (hρ s hs) hz (by linarith [mem_Ici.mp hs])

theorem bounded_zV (hmρ : Measurable ρ) (hρ : ∀ s≥0, 0 ≤ ρ s)
    (hρI : IntegrableOn ρ (Ici 0)) (z : ℝ) (hz : 0 < z) :
    0 ≤ z*V ρ z ∧ z*V ρ z ≤ B₀ ρ := by
  unfold V B₀
  rw [← integral_const_mul]
  have hInt := (V_integrable hmρ hρ hρI z hz).const_mul z
  have hh : ∀ s∈Ici (0:ℝ), 0 ≤ z*(ρ s/(s+z)) ∧ z*(ρ s/(s+z)) ≤ ρ s := by
    intro s hs
    have hnon := nonneg_div_density ρ z s hz hs (hρ s hs)
    refine ⟨mul_nonneg hz.le hnon, ?_⟩
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith [mem_Ici.mp hs])).2
    nlinarith [mul_nonneg (hρ s hs) (mem_Ici.mp hs)]
  exact ⟨integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ici).2
    (Eventually.of_forall fun s hs => (hh s hs).1)),
    integral_mono_ae hInt hρI ((ae_restrict_iff' measurableSet_Ici).2
      (Eventually.of_forall fun s hs => (hh s hs).2))⟩

/-- Exact identity z(B₀-zV) with the physical low/high splitting over
continuous Lebesgue measure, including no implicit UV cutoff. -/
theorem cut_partition (hmρ : Measurable ρ) (hρ : ∀ s≥0, 0 ≤ ρ s)
    (hρI : IntegrableOn ρ (Ici 0)) (m z : ℝ) (hm : 0 < m) (hz : 0 < z) :
    z*(B₀ ρ-z*V ρ z)=lowCut ρ m z+highCut ρ m z := by
  have hInt := cutDensity_integrable hmρ hρ hρI z hz
  have hLow : Icc (0:ℝ) m ⊆ Ici 0 := fun _ hx => hx.1
  have hHigh : Ioi m ⊆ Ici 0 := fun _ hx => (hm.trans hx).le
  have hd : Disjoint (Icc (0:ℝ) m) (Ioi m) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂)
  have hu : Icc (0:ℝ) m ∪ Ioi m = Ici 0 := by
    ext s
    simp only [mem_union, mem_Icc, mem_Ioi, mem_Ici]
    constructor
    · rintro (⟨a, _⟩ | hh)
      · exact a
      · exact (hm.trans hh).le
    · intro hs
      exact (le_or_gt s m).imp_left fun t => ⟨hs,t⟩
  have hSplit := setIntegral_union hd measurableSet_Ioi (hInt.mono_set hLow)
    (hInt.mono_set hHigh)
  rw [hu] at hSplit
  unfold lowCut highCut
  rw [← hSplit]
  unfold B₀ V
  rw [← integral_const_mul, ← integral_sub hρI ((V_integrable hmρ hρ hρI z hz).const_mul z),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ici
  intro s hs
  dsimp only
  unfold cutDensity
  field_simp [show s+z ≠ 0 by linarith [mem_Ici.mp hs]]
  ring

/-- Bounded low contribution and bounded finite-energy offset δ(L) suffice
for the actual remainder χ·lowCut + δ(L)·zV. This is not an extra fitted datum. -/
theorem physical_remainder_bounded (hmρ : Measurable ρ) (hρ : ∀ s≥0, 0 ≤ ρ s)
    (hρI : IntegrableOn ρ (Ici 0)) (m χ : ℝ) (hm : 0 < m) (δ : ℝ → ℝ)
    (Mδ : ℝ) (hδ : ∀ᶠ L in atTop, |δ L| ≤ Mδ) :
    ∀ᶠ L : ℝ in atTop,
      |χ*lowCut ρ m (m*Real.exp L) + δ L * ((m*Real.exp L)*V ρ (m*Real.exp L))| ≤
        |χ| * (m*B₀ ρ) + Mδ*B₀ ρ := by
  filter_upwards [hδ] with L hL
  have hz : 0 < m*Real.exp L := by positivity
  obtain ⟨hln, hlu⟩ := bounded_low_part hmρ hρ hρI m _ hm hz
  obtain ⟨hvn, hvu⟩ := bounded_zV hmρ hρ hρI _ hz
  have hM : 0 ≤ Mδ := (abs_nonneg _).trans hL
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hln, abs_of_nonneg hvn]
  exact add_le_add (mul_le_mul_of_nonneg_left hlu (abs_nonneg _)) (mul_le_mul hL hvu hvn hM)

/-- The normalized canonical determinant has non-integrable vacuum trace for
the actual positive continuum moments B₀ and V. The finite offset δ of the
retarded denominator may be any eventually bounded physical offset; no
independent remainder bound for the low-energy spectral integral is assumed. -/
theorem continuum_vacuum_divergence
    (c K δ : ℝ → ℝ) (m F χ C₀ cInf M_rescaled Mδ q : ℝ)
    (hm : 0 < m) (hF : 0 < F) (hχ : 0 < χ) (hκ : 0 < 1-χ*B₀ ρ)
    (hcInf : 0 < cInf) (hC₀ : C₀ ≠ 0)
    (hmρ : Measurable ρ) (hρ : ∀ s≥0, 0 ≤ ρ s)
    (hρI : IntegrableOn ρ (Ici 0))
    (hcM : Measurable c) (hKM : Measurable K)
    (hK : Tendsto (fun t : ℝ => K (m*Real.exp t)/t) atTop (𝓝 C₀))
    (hc : Tendsto c atTop (𝓝 cInf))
    (hbound : ∀ t>0, |Vacuum.profileCoefficient c K m F t| ≤ M_rescaled)
    (hδ : ∀ᶠ L in atTop, |δ L| ≤ Mδ)
    (hTail : ∀ s>m, ρ s = c s*(K s/(F*s))^2) :
    let D := fun z : ℝ =>
      (1+(-χ*z+δ (Real.log (z/m)))*V ρ z)/(1-χ*B₀ ρ)
    ¬ IntegrableOn (fun z : ℝ => z*Real.log (D z)) (Ioi q) := by
  intro D
  let κ := 1-χ*B₀ ρ
  let rem := fun L : ℝ =>
    χ*lowCut ρ m (m*Real.exp L) + δ L * ((m*Real.exp L)*V ρ (m*Real.exp L))
  apply Trace.actual_canonical_vacuum_divergence D rem c K m F χ κ C₀ cInf
    M_rescaled (|χ| * (m*B₀ ρ) + Mδ*B₀ ρ) q hm hF hχ hκ hcInf hC₀
    hcM hKM hK hc hbound (physical_remainder_bounded hmρ hρ hρI m χ hm δ Mδ hδ)
  refine Eventually.of_forall (fun L => ?_)
  have hz : 0 < m*Real.exp L := by positivity
  dsimp [D]
  rw [mul_div_cancel_left₀ _ hm.ne', Real.log_exp]
  rw [Trace.determinant_ratio_exact _ _ _ _ _ _ rfl hκ hz,
    cut_partition hmρ hρ hρI m _ hm hz]
  have he : highCut ρ m (m*Real.exp L) =
      ∫ s in Ioi m, s*(m*Real.exp L)/(s+m*Real.exp L) * (c s*(K s/(F*s))^2) := by
    unfold highCut
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp [cutDensity]
    rw [hTail s hs]
  rw [he]
  dsimp [rem, κ]
  ring

#print axioms cutDensity_nonneg
#print axioms cutDensity_le_z
#print axioms low_cutDensity_le_m
#print axioms cutDensity_integrable
#print axioms bounded_low_part
#print axioms V_integrable
#print axioms continuum_vacuum_divergence
#print axioms cut_partition
#print axioms bounded_zV
#print axioms physical_remainder_bounded
end SAQG.Release.SpectralMass
