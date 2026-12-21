import Release.RecordResolvent
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! The literal four-dimensional Euclidean vacuum integral in Part V.
Mathlib's Haar polar disintegration and the squaring substitution are
applied to the Lebesgue volume of the four physical momentum coordinates. -/

namespace SAQG.Release.FourDimensional
open Filter MeasureTheory Set
open scoped Topology BigOperators
open SpectralMass RecordResolvent

abbrev Momentum := EuclideanSpace ℝ (Fin 4)

/-- The radial variable in the vacuum determinant is precisely p². -/
theorem momentum_sq (p : Momentum) : ‖p‖^2 = ∑ i : Fin 4, (p i)^2 :=
  EuclideanSpace.real_norm_sq_eq p

theorem unit_ball_volume : volume (Metric.ball (0 : Momentum) 1) =
    ENNReal.ofReal (Real.pi^2/2) := by
  norm_num [InnerProductSpace.volume_ball_of_dim_even (k := 2)
    (show Module.finrank ℝ Momentum = 2*2 by simp [Momentum]) (0 : Momentum) 1]

/-- Angular integration and z=r² produce exactly π² z dz, not merely
a weight comparable to z. -/
theorem radial_volume (f : ℝ → ℝ) :
    (∫ p : Momentum, f (‖p‖^2)) = Real.pi^2 * ∫ z in Ioi 0, z*f z := by
  have hp := integral_fun_norm_addHaar (volume : Measure Momentum)
    (fun r : ℝ => f (r^2))
  have step := integral_comp_rpow_Ioi_of_pos (g := fun z : ℝ => z*f z)
    (show 0 < (2:ℝ) by norm_num)
  norm_num only [show (2:ℝ)-1 = 1 by norm_num,
    Real.rpow_one, Real.rpow_two, smul_eq_mul] at step
  have step' : (∫ r in Ioi (0:ℝ), 2*(r^3*f (r^2))) =
      ∫ z in Ioi (0:ℝ), z*f z := by
    rw [← step]
    exact setIntegral_congr_fun measurableSet_Ioi (fun r _ => by ring)
  have hball : (volume : Measure Momentum).real (Metric.ball 0 1) = Real.pi^2/2 := by
    rw [Measure.real, unit_ball_volume, ENNReal.toReal_ofReal (by positivity)]
  rw [hp, finrank_euclideanSpace_fin, hball]
  norm_num only [show (4:ℕ)-1 = 3 by norm_num, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  rw [← step', integral_const_mul]
  ring

/-- Bochner integrability in momentum coordinates is exactly radial
integrability with the z weight away from the zero-measure origin. -/
theorem radial_integrable_iff (f : ℝ → ℝ) :
    Integrable (fun p : Momentum => f (‖p‖^2)) ↔
      IntegrableOn (fun z : ℝ => z*f z) (Ioi 0) := by
  have h := integrable_fun_norm_addHaar (volume : Measure Momentum)
    (f := fun r : ℝ => f (r^2))
  have step := integrableOn_Ioi_comp_rpow_iff' (fun z : ℝ => z*f z)
    (p := (2:ℝ)) (by norm_num)
  norm_num only [show (2:ℝ)-1 = 1 by norm_num,
    Real.rpow_one, Real.rpow_two, smul_eq_mul] at step
  rw [h, finrank_euclideanSpace_fin]
  rw [← step]
  exact integrableOn_congr_fun (fun r _ => by norm_num only [show (4:ℕ)-1 = 3 by norm_num, smul_eq_mul]; ring)
    measurableSet_Ioi

theorem radial_tail_integrable_iff (f : ℝ → ℝ) (q : ℝ) (hq : 0 ≤ q) :
    IntegrableOn (fun p : Momentum => f (‖p‖^2)) {p | q < ‖p‖^2} ↔
      IntegrableOn (fun z : ℝ => z*f z) (Ioi q) := by
  have hm : Measurable (fun p : Momentum => ‖p‖^2) := by fun_prop
  have hs : MeasurableSet {p : Momentum | q < ‖p‖^2} := measurableSet_Ioi.preimage hm
  rw [← integrable_indicator_iff hs]
  have hp : {p : Momentum | q < ‖p‖^2}.indicator (fun p => f (‖p‖^2)) =
      (fun p : Momentum => (Ioi q).indicator f (‖p‖^2)) := by
    funext p
    by_cases h : q < ‖p‖^2 <;> simp [indicator, h]
  rw [hp, radial_integrable_iff]
  have hw : (fun z : ℝ => z*((Ioi q).indicator f z)) =
      (Ioi q).indicator (fun z : ℝ => z*f z) := by
    funext z
    by_cases h : q < z <;> simp [indicator, h]
  rw [hw, integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
    inter_eq_left.mpr (show Ioi q ⊆ Ioi (0:ℝ) from fun _ hz => hq.trans_lt hz)]

/-- Literal four-dimensional nonabsolute integrability of the canonical
two-measure log determinant, on every exterior squared-momentum region.
It still assumes the physical channel and UV law stated in the paper. -/
theorem canonical_vacuum_4d (ν : Measure ℝ) (ρ c K : ℝ → ℝ)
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
    ¬ IntegrableOn (fun p : Momentum => Real.log (D (‖p‖^2))) {p | q < ‖p‖^2} := by
  intro D h
  exact canonical_two_measure_vacuum ν ρ c K m F χ C₀ cInf M_rescaled η τ q
    hm hF hχ hκ hcInf hC₀ hmρ hρ hρI hcM hKM hK hc hbound hTail hτ hν hq
    ((radial_tail_integrable_iff (fun z => Real.log (D z)) q hq).mp h)

#print axioms momentum_sq
#print axioms unit_ball_volume
#print axioms radial_volume
#print axioms radial_integrable_iff
#print axioms radial_tail_integrable_iff
#print axioms canonical_vacuum_4d

end SAQG.Release.FourDimensional
