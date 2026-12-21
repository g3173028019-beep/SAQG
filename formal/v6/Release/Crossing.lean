import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-! Part V, rev:disp / rev:null / rev:band. The dispersion/contour hypothesis
is a property of the reduced full amplitude, not an axiom of this module.
For diffuse data μ is Lebesgue measure. The algebra also works for resolution
measures admitting atoms, with the lower/upper cut conventions kept explicit.
-/
namespace SAQG.Release.Crossing
open MeasureTheory Set Filter
open scoped ENNReal

/-- Nonnegative measured values, including the same-channel bound on a resolved
record. All coherent paths to the record are already combined in `record`. -/
structure ResolvedWeights where
  C : ℕ → ℝ → ℝ
  D : ℕ → ℝ → ℝ
  record : ℝ → ℝ
  evenOnly : ∀ j a, ¬ Even j → C j a = 0
  oppositeMin : ∀ j a, j < 4 → D j a = 0
  C_nonneg : ∀ j a, 0 ≤ C j a
  D_nonneg : ∀ j a, 0 ≤ D j a
  record_nonneg : ∀ a, 0 ≤ record a
  record_subchannel : ∀ a, record a ≤ C 2 a
  hardSum : ∀ a, Summable (fun j => C j a + D j a)
  equalWeighted : ∀ a, Summable (fun j : ℕ => ((j : ℝ)*((j:ℝ)+1))*C j a)

noncomputable def posAngular (w : ResolvedWeights) (a : ℝ) : ℝ :=
  (∑' j : ℕ, ((j:ℝ)*((j:ℝ)+1))*w.C j a) +
  ∑' j : ℕ, (((j:ℝ)+5)*((j:ℝ)+6)-21)*w.D (j+5) a

noncomputable def totalWeight (w : ResolvedWeights) (a : ℝ) : ℝ :=
  ∑' j, (w.C j a + w.D j a)

noncomputable def massDen (k : ℕ) (a : ℝ) : ℝ := Real.pi * a^k

noncomputable def positiveDensity (w : ResolvedWeights) (a : ℝ) : ℝ :=
  posAngular w a / massDen 6 a

noncomputable def spinFourDensity (w : ResolvedWeights) (a : ℝ) : ℝ :=
  w.D 4 a / massDen 6 a

noncomputable def totalHardDensity (w : ResolvedWeights) (a : ℝ) : ℝ :=
  totalWeight w a / massDen 5 a

noncomputable def recordDensity (w : ResolvedWeights) (B : Set ℝ) (a : ℝ) : ℝ :=
  B.indicator w.record a / massDen 6 a

/-- Sign split in rev:null. Casting j only after multiplication in ℕ would
silently truncate the negative spin-four term; it is in ℝ here. -/
theorem crossed_spin_coefficient (j : ℕ) (hj : 4 ≤ j) :
    ((j:ℝ)*((j:ℝ)+1)-21 = -1 ↔ j=4) ∧
    (j ≠ 4 → 0 ≤ (j:ℝ)*((j:ℝ)+1)-21) := by
  constructor
  · constructor
    · intro h
      by_contra he
      have h5 : (5:ℝ) ≤ j := by exact_mod_cast (show 5 ≤ j by omega)
      nlinarith
    · rintro rfl
      norm_num
  · intro he
    have h5 : (5:ℝ) ≤ j := by exact_mod_cast (show 5 ≤ j by omega)
    nlinarith

theorem positiveAngular_ge_record (w : ResolvedWeights) (a : ℝ) :
    6*w.record a ≤ posAngular w a := by
  have hh : ∀ j : ℕ, 0 ≤ ((j:ℝ)*((j:ℝ)+1))*w.C j a := by
    intro j
    exact mul_nonneg (by positivity) (w.C_nonneg _ _)
  have hsingle := (w.equalWeighted a).le_tsum (2:ℕ) (fun j _ => hh j)
  have ho : 0 ≤ ∑' j : ℕ, (((j:ℝ)+5)*((j:ℝ)+6)-21)*w.D (j+5) a := by
    apply tsum_nonneg
    intro j
    apply mul_nonneg _ (w.D_nonneg _ _)
    have hj : (0:ℝ) ≤ j := by positivity
    nlinarith
  norm_num at hsingle
  unfold posAngular
  linarith [w.record_subchannel a]

theorem totalWeight_ge_spinFour (w : ResolvedWeights) (a : ℝ) :
    w.D 4 a ≤ totalWeight w a := by
  have hsingle := (w.hardSum a).le_tsum (4:ℕ)
    (fun j _ => add_nonneg (w.C_nonneg j a) (w.D_nonneg j a))
  unfold totalWeight
  linarith [w.C_nonneg 4 a]

/-- Integral form of the hypotheses. `hardNull` is the first transfer
derivative identity, after subtracting known light poles. `remainder`
therefore explicitly retains the low energy, subtractions, and contours.
Integrability hypotheses prevent interpretations of divergent integrals as 0.
-/
structure HardData (μ : Measure ℝ) where
  w : ResolvedWeights
  r : ℝ
  r_pos : 0 < r
  band : Set ℝ
  band_meas : MeasurableSet band
  band_subset : band ⊆ Ici r
  remainder : ℝ
  realPos : IntegrableOn (positiveDensity w) (Ici r) μ
  spinFour : IntegrableOn (spinFourDensity w) (Ici r) μ
  totalHard : IntegrableOn (totalHardDensity w) (Ici r) μ
  production : IntegrableOn (recordDensity w band) (Ici r) μ
  hardNull : (∫ a in Ici r, positiveDensity w a ∂μ) -
    (∫ a in Ici r, spinFourDensity w a ∂μ) = remainder

noncomputable def HardData.Brec {μ : Measure ℝ} (d : HardData μ) : ℝ :=
  ∫ a in Ici d.r, recordDensity d.w d.band a ∂μ

noncomputable def HardData.Ar {μ : Measure ℝ} (d : HardData μ) : ℝ :=
  ∫ a in Ici d.r, totalHardDensity d.w a ∂μ

/-- For s>r, the physical hard response cannot all be delayed past s
when the measured production band, hard moment and contour satisfy the
manuscript assumptions. [r,s] and (s,∞) partition [r,∞) even with atoms. -/
theorem finite_band_requirement {μ : Measure ℝ} (d : HardData μ) (s : ℝ) (hs : d.r < s) :
    (∫ a in Icc d.r s, spinFourDensity d.w a ∂μ) ≥
      6*d.Brec - |d.remainder| - d.Ar/s := by
  have hs0 := lt_trans d.r_pos hs
  have hlow : Icc d.r s ⊆ Ici d.r := fun _ hx => hx.1
  have hhigh : Ioi s ⊆ Ici d.r := fun _ hx => le_trans hs.le hx.le
  have hj : ∀ a ∈ Ici d.r, 6*recordDensity d.w d.band a ≤ positiveDensity d.w a := by
    intro a ha
    have hd : 0 < massDen 6 a := mul_pos Real.pi_pos (pow_pos (lt_of_lt_of_le d.r_pos ha) _)
    unfold recordDensity positiveDensity
    rw [← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hd).2
    by_cases hba : a ∈ d.band
    · simpa [hba] using positiveAngular_ge_record d.w a
    · simpa [hba] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) (d.w.record_nonneg a)).trans (positiveAngular_ge_record d.w a)
  have hbInt := integral_mono_ae (d.production.const_mul 6) d.realPos
    ((ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall hj))
  have hB : 6*d.Brec ≤ ∫ a in Ici d.r, positiveDensity d.w a ∂μ := by
    simpa [HardData.Brec, integral_const_mul] using hbInt
  have hTailPt : ∀ a ∈ Ioi s, spinFourDensity d.w a ≤ totalHardDensity d.w a / s := by
    intro a ha
    have hap : 0 < a := lt_trans hs0 ha
    have den5 : 0 < massDen 5 a := mul_pos Real.pi_pos (pow_pos hap _)
    have na : 0 ≤ d.w.D 4 a / massDen 5 a := div_nonneg (d.w.D_nonneg _ _) den5.le
    unfold spinFourDensity totalHardDensity
    have hd : massDen 6 a = massDen 5 a * a := by unfold massDen; rw [pow_succ, mul_assoc]
    rw [hd, ← div_div]
    calc
      _ ≤ (d.w.D 4 a / massDen 5 a) / s := div_le_div_of_nonneg_left na hs0 ha.le
      _ ≤ _ := (div_le_div_iff_of_pos_right hs0).2
        ((div_le_div_iff_of_pos_right den5).2 (totalWeight_ge_spinFour d.w a))
  have hTailInt : (∫ a in Ioi s, spinFourDensity d.w a ∂μ) ≤
      (∫ a in Ioi s, totalHardDensity d.w a ∂μ) / s := by
    have hh := integral_mono_ae (d.spinFour.mono_set hhigh)
      ((d.totalHard.mono_set hhigh).div_const s)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hTailPt))
    simpa [integral_div] using hh
  have hTotNonneg : ∀ a ∈ Ici d.r, 0 ≤ totalHardDensity d.w a := by
    intro a ha
    apply div_nonneg ((d.w.D_nonneg 4 a).trans (totalWeight_ge_spinFour d.w a))
    exact mul_nonneg Real.pi_pos.le (pow_nonneg (lt_of_lt_of_le d.r_pos ha).le _)
  have hIntMono : (∫ a in Ioi s, totalHardDensity d.w a ∂μ) ≤ d.Ar := by
    exact setIntegral_mono_set d.totalHard
      ((ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall hTotNonneg))
      (Eventually.of_forall hhigh)
  have ht := hTailInt.trans ((div_le_div_iff_of_pos_right hs0).mpr hIntMono)
  have hu : Icc d.r s ∪ Ioi s = Ici d.r := by
    ext a
    simp only [mem_union, mem_Icc, mem_Ioi, mem_Ici]
    constructor
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact hs.le.trans h.le
    · intro h
      exact (le_or_gt a s).imp_left (fun h' => ⟨h,h'⟩)
  have hdj : Disjoint (Icc d.r s) (Ioi s) := Set.disjoint_left.mpr
    (fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂)
  have hsplit := setIntegral_union hdj measurableSet_Ioi
    (d.spinFour.mono_set hlow) (d.spinFour.mono_set hhigh)
  rw [hu] at hsplit
  linarith [d.hardNull, le_abs_self d.remainder]

#print axioms crossed_spin_coefficient
#print axioms positiveAngular_ge_record
#print axioms totalWeight_ge_spinFour
#print axioms finite_band_requirement
end SAQG.Release.Crossing
