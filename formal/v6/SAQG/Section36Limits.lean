import Release.MetricContinuum
import Release.HighEnergyPV
import Release.Crossing

/-! The scope distinction at original §36 ll. 9414–9427: the material
formation coefficient and the real elastic asymptotic are properties of
the same input; declining production does not restore the elastic disk.
The fixed-transfer crossing result is an independent implication with its
hard-band null relation and infrared/contour remainder retained. -/
noncomputable section
open Filter Set MeasureTheory Complex
open scoped Topology
namespace SAQG.Sections.Conclusion
open SAQG.Release.Scattering SAQG.Release.HighEnergyPV
open SAQG.Release.Crossing SAQG.Release.MetricContinuum
set_option autoImplicit false

theorem original_same_tidal_profile_formation_falls_and_elastic_fails
    (g n v : ℝ → ℝ) (F G N : ℝ) (hF : 0<F)
    (hg : ∀ᶠ s : ℝ in atTop, |g s| ≤ G*(Real.log s)^2/s^4)
    (hn : ∀ᶠ s : ℝ in atTop, 0≤n s ∧ n s≤N/(Real.log s)^2)
    (hn₀ : 0≤ᵐ[volume] n) (hw : Integrable (fun y=>g y^2*n y))
    (hm : Measurable (fun y=>g y^2*n y))
    (hread : (∫ y : ℝ,v y*(g y*n y))≠0)
    (hd : ∀ᶠ y : ℝ in atTop,DifferentiableAt ℝ (fun t=>g t^2*n t) y)
    (hderiv : Tendsto (fun y : ℝ=>y^2*|deriv (fun t=>g t^2*n t) y|) atTop (𝓝 0)) :
    Tendsto (fun s : ℝ=>Real.pi*s^6/(12*F^2)*g s^2*n s) atTop (𝓝 0) ∧
    (∀ᶠ s : ℝ in atTop, ¬‖1+2*Complex.I*spinTwo (fun y=>g y^2*n y) F s‖≤1) :=
  ⟨absorption_tends_to_zero g n F G N hF hg hn,
    elastic_smooth_tail_exits_disk_of_readout g n v F hF hn₀ hw hm hread hd hderiv⟩

/-- No claim about the hard moment follows from the sign of formation.
Under the separately supplied dispersion relation, the strictly positive
margin yields a concrete finite cutoff, including the endpoint. -/
theorem original_conclusion_crossed_strength_at_finite_cutoff
    {μ : Measure ℝ} (D : HardData μ) (H : 0<6*D.Brec-|D.remainder|) :
    let s := max D.r (D.Ar/(6*D.Brec-|D.remainder|))+1
    D.r<s ∧ 0<∫ a in Icc D.r s,spinFourDensity D.w a ∂μ := by
  intro s
  have L : D.r<s := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have P : 0<s := D.r_pos.trans L
  have R : D.Ar/(6*D.Brec-|D.remainder|)<s :=
    lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have K : D.Ar/s<6*D.Brec-|D.remainder| :=
    (div_lt_iff₀ P).mpr (by
      have J := (div_lt_iff₀ H).mp R
      rwa [mul_comm] at J)
  have J := finite_band_requirement D s L
  exact ⟨L,lt_of_lt_of_le (sub_pos.mpr K) J⟩

#print axioms original_same_tidal_profile_formation_falls_and_elastic_fails
#print axioms original_conclusion_crossed_strength_at_finite_cutoff
#print axioms SAQG.Release.MetricContinuum.central_optical_exact_pos
end SAQG.Sections.Conclusion
