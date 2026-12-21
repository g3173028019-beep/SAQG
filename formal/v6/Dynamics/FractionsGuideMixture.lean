import Dynamics.FractionsGuideSupport

/-! §19 uses the original measured law, not just a freely selected
mixture. These identities derive the split from the actual Stieltjes
measure, including the scalar-only case. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory SAQG.Full.Dynamics
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1150000

theorem actual_guide_bottom_positive (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) : 0<guideF P 0 := by
  rw [guideF_matches P 0 le_rfl]
  have H := (compressedPort_bound P 0 0 δ le_rfl le_rfl hδ hg).1
  exact inv_pos.mpr (by simpa [compressedPort] using H)

theorem actual_guide_atom_pos_le_one (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) :
    0<guideAtomWeight P ∧ guideAtomWeight P≤1 := by
  have H := (guide_derivative_signs P 0 δ le_rfl hδ hg).1
  unfold guideAtomWeight
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le H),inv_le_one_of_one_le₀ H⟩

theorem actual_guide_residual_support (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) :
    ∀ᵐ y ∂guideResidual P δ hδ hg,guideF P 0<y := by
  let ν := (guideCDF P δ hδ hg).measure
  let y₀ := guideF P 0
  let R := ν.restrict (Ioi y₀)
  change ∀ᵐ y ∂((R univ)⁻¹ • R),y∈Ioi y₀
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioi) _

theorem actual_guide_residual_isFinite (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) :
    IsFiniteMeasure (guideResidual P δ hδ hg) := by
  let ν := (guideCDF P δ hδ hg).measure
  let R := ν.restrict (Ioi (guideF P 0))
  have hr : R univ≤ν univ := (Measure.le_iff.mp Measure.restrict_le_self) univ MeasurableSet.univ
  have hν : ν univ=1 := guide_measure_unit P δ hδ hg
  rw [hν] at hr
  constructor
  change ((R univ)⁻¹ • R) univ < ⊤
  rw [smul_apply,smul_eq_mul]
  by_cases h : R univ=0
  · simp [h]
  · rw [ENNReal.inv_mul_cancel h (hr.trans_lt ENNReal.one_lt_top).ne]
    exact ENNReal.one_lt_top

theorem actual_guide_measure_atom_residual (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) :
    (guideCDF P δ hδ hg).measure=
      ENNReal.ofReal (guideAtomWeight P) • Measure.dirac (guideF P 0)+
      ENNReal.ofReal (1-guideAtomWeight P) • guideResidual P δ hδ hg := by
  let ν := (guideCDF P δ hδ hg).measure
  let y₀ := guideF P 0
  let p₀ := guideAtomWeight P
  let R := ν.restrict (Ioi y₀)
  have hP := actual_guide_atom_pos_le_one P δ hδ hg
  have hν : ν univ=1 := guide_measure_unit P δ hδ hg
  have hA : ν {y₀}=ENNReal.ofReal p₀ := guide_measure_edge_atom P δ hδ hg
  have hB : ν (Iio y₀)=0 := guide_measure_open_below P δ hδ hg
  have hSupport : ∀ᵐ y ∂ν,y∈Ici y₀ := by
    simp only [ae_iff,mem_Ici,not_le]
    change ν (Iio y₀)=0
    exact hB
  have hN : ν.restrict (Ici y₀)=ν := Measure.restrict_eq_self_of_ae_mem hSupport
  have hE : ({y₀}:Set ℝ)∪Ioi y₀=Ici y₀ := by
    ext y
    simp only [mem_union,mem_singleton_iff,mem_Ioi,mem_Ici]
    constructor
    · rintro (rfl|hh); exact le_rfl; exact hh.le
    · intro h
      rcases eq_or_lt_of_le h with eq|lt
      · exact Or.inl eq.symm
      · exact Or.inr lt
  have hd : Disjoint ({y₀}:Set ℝ) (Ioi y₀) := by simp
  have hνsplit : ν=ENNReal.ofReal p₀ • Measure.dirac y₀+R := by
    calc
      ν=ν.restrict (Ici y₀) := hN.symm
      _=_ := by rw [←hE,Measure.restrict_union hd measurableSet_Ioi,Measure.restrict_singleton,hA]
  have hs : ENNReal.ofReal p₀+R univ=1 := by
    have e := congrArg (fun m : Measure ℝ => m univ) hνsplit.symm
    simpa only [add_apply,smul_apply,Measure.dirac_apply_of_mem (mem_univ y₀),
      smul_eq_mul,mul_one,hν] using e
  have hm : R univ=ENNReal.ofReal (1-p₀) := by
    apply (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp
    rw [hs,←ENNReal.ofReal_add hP.1.le (sub_nonneg.mpr hP.2)]
    rw [show p₀+(1-p₀)=1 by ring,ENNReal.ofReal_one]
  change ν=ENNReal.ofReal p₀ • Measure.dirac y₀+ENNReal.ofReal (1-p₀) • ((R univ)⁻¹ • R)
  rw [hνsplit,←hm]
  by_cases hR : R univ=0
  · simp [Measure.measure_univ_eq_zero.mp hR]
  · rw [smul_smul,ENNReal.mul_inv_cancel hR (by rw [hm]; exact ENNReal.ofReal_ne_top),one_smul]

theorem actual_guide_integral_atom_residual (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) (f : ℝ→ℝ)
    (hf : Integrable f (guideResidual P δ hδ hg)) :
    (∫ y,f y ∂(guideCDF P δ hδ hg).measure)=guideAtomWeight P*f (guideF P 0)+
      (1-guideAtomWeight P)*(∫ y,f y ∂guideResidual P δ hδ hg) := by
  have hp := actual_guide_atom_pos_le_one P δ hδ hg
  have hδf : Integrable f (Measure.dirac (guideF P 0)) := integrable_dirac (by simp)
  rw [actual_guide_measure_atom_residual P δ hδ hg,
    integral_add_measure (hδf.smul_measure ENNReal.ofReal_ne_top) (hf.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal hp.1.le,ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  rfl

#print axioms actual_guide_bottom_positive
#print axioms actual_guide_atom_pos_le_one
#print axioms actual_guide_residual_support
#print axioms actual_guide_residual_isFinite
#print axioms actual_guide_measure_atom_residual
#print axioms actual_guide_integral_atom_residual
end
end SAQG.Full.Dynamics.Fractions
