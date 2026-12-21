import Dynamics.Section16Reciprocal

/-! The source's actual compliance Stieltjes measure and its true real
tail. Retains the genuine threshold atom; all lower cutoffs are strict. -/
namespace SAQG.Full.Dynamics.MovingShearNuBase
open SAQG.Quantum MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 600000

variable {ι : Type*} [Fintype ι]

def actualNu (S : SpectralPort ι) (δ : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) : Measure ℝ :=
  (guideCDF S.dynamics δ hd (S.dynamics_gap δ hg)).measure

private theorem cdf_atBot (S : SpectralPort ι) (δ : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) :
    Tendsto (guideCDF S.dynamics δ hd (S.dynamics_gap δ hg)) atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot (guideF S.dynamics 0)] with y hy
  change (0:ℝ)=ite (guideF S.dynamics 0≤y) _ _
  rw [ite_eq_right (not_le_of_gt hy)]

theorem original_nu_ae_occupied (S : SpectralPort ι) (δ : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) :
    ∀ᵐ y ∂actualNu S δ hd hg, guideF S.dynamics 0≤y := by
  rw [ae_iff]
  simp only [not_le]
  exact guide_measure_open_below S.dynamics δ hd (S.dynamics_gap δ hg)

theorem original_compliance_real_tail_eq (S : SpectralPort ι) (δ : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (y : ℝ) :
    (actualNu S δ hd hg).real (Ioi y)=1-guideCDF S.dynamics δ hd (S.dynamics_gap δ hg) y := by
  let C := guideCDF S.dynamics δ hd (S.dynamics_gap δ hg)
  have HU : C.measure univ=1 := guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)
  let _ : IsProbabilityMeasure C.measure := ⟨HU⟩
  have B : Tendsto C atBot (𝓝 0) := cdf_atBot S δ hd hg
  have CY : 0≤C y := C.mono.le_of_tendsto B y
  have CL : C.measure (Iic y)=ENNReal.ofReal (C y) := by
    rw [C.measure_Iic B,sub_zero]
  have Q : ENNReal.ofReal (C y)≤ENNReal.ofReal 1 := by
    rw [← CL,ENNReal.ofReal_one,← HU]
    exact measure_mono (subset_univ _)
  have U : C y≤1 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 Q
  change (C.measure (Ioi y)).toReal=1-C y
  rw [show Ioi y=(Iic y)ᶜ by ext z; simp,
    measure_compl measurableSet_Iic (measure_ne_top C.measure _),HU,CL,
    ←ENNReal.ofReal_one,←ENNReal.ofReal_sub _ CY,ENNReal.toReal_ofReal (sub_nonneg.mpr U)]

#print axioms original_nu_ae_occupied
#print axioms original_compliance_real_tail_eq
end
end SAQG.Full.Dynamics.MovingShearNuBase
