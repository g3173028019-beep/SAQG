import Dynamics.PressureShareMeasuredLine
import Dynamics.RingKineticAnti
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Replace the infinite-line cut by the actual periodic/antiperiodic
axial modes of the same held proper masses. No constant continuum
inertia is assigned to a finite circumference. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal Topology
set_option maxHeartbeats 1200000

def measuredRingPressureWeight (majorana anti : Bool) (m ell : ℝ) (n : ℤ) :=
  ell⁻¹*(if majorana then kineticMajoranaMode m (kineticTwistedMomentum anti ell n)
      else kineticScalarMode m (kineticTwistedMomentum anti ell n))

def measuredRingPressurePairSq (anti : Bool) (m ell : ℝ) (n : ℤ) :=
  (2*kineticModeEnergy m (kineticTwistedMomentum anti ell n))^2

def correspondingRingPressureImage (majorana anti : Bool) (m ℓ : ℝ) (hm : 0<m) :=
  if majorana then kineticMajoranaRing m hm (kineticTwistAngle anti) ℓ
  else kineticScalarRing m hm (kineticTwistAngle anti) ℓ

theorem measured_ring_pressure_weight_nonneg (majorana anti : Bool) (m ℓ : ℝ)
    (hm : 0<m) (hℓ : 0<ℓ) (n : ℤ) :
    0≤measuredRingPressureWeight majorana anti m ℓ n := by
  cases majorana <;> unfold measuredRingPressureWeight
  · exact mul_nonneg (inv_nonneg.2 hℓ.le) (kineticScalarMode_pos _ _ hm).le
  · exact mul_nonneg (inv_nonneg.2 hℓ.le) (kineticMajoranaMode_nonneg _ _)

theorem measured_ring_pressure_actual_hasSum (majorana anti : Bool) (m ℓ : ℝ)
    (hm : 0<m) (hℓ : 0<ℓ) :
    HasSum (measuredRingPressureWeight majorana anti m ℓ)
      (correspondingRingPressureImage majorana anti m ℓ hm) := by
  cases majorana <;> cases anti
  · exact kineticScalar_periodic_hasSum m ℓ hm hℓ
  · exact kineticScalar_antiperiodic_hasSum m ℓ hm hℓ
  · exact kineticMajorana_periodic_hasSum m ℓ hm hℓ
  · exact kineticMajorana_antiperiodic_hasSum m ℓ hm hℓ

theorem measured_ring_pressure_gap (anti : Bool) (m ℓ : ℝ) (n : ℤ) :
    4*m^2≤measuredRingPressurePairSq anti m ℓ n := by
  unfold measuredRingPressurePairSq kineticModeEnergy
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (kineticTwistedMomentum anti ℓ n)]

def actualRingPressureCutMeasure (majorana anti : Bool) (m ℓ : ℝ) : Measure ℝ :=
  Measure.sum (fun n => ENNReal.ofReal (measuredRingPressureWeight majorana anti m ℓ n) •
    Measure.dirac (measuredRingPressurePairSq anti m ℓ n))

theorem actual_ring_pressure_uncut_mass (majorana anti : Bool) (m ℓ : ℝ)
    (hm : 0<m) (hℓ : 0<ℓ) :
    actualRingPressureCutMeasure majorana anti m ℓ univ =
      ENNReal.ofReal (correspondingRingPressureImage majorana anti m ℓ hm) := by
  unfold actualRingPressureCutMeasure
  simp only [Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,Measure.dirac_apply',
    MeasurableSet.univ,Set.indicator_of_mem,Set.mem_univ,smul_eq_mul,Pi.one_apply,mul_one]
  have H := measured_ring_pressure_actual_hasSum majorana anti m ℓ hm hℓ
  rw [← ENNReal.ofReal_tsum_of_nonneg (measured_ring_pressure_weight_nonneg majorana anti m ℓ hm hℓ)
    H.summable,H.tsum_eq]

def actualRingPressureCut (majorana anti : Bool) (m ℓ : ℝ) (hm : 0<m) (hℓ : 0<ℓ) :
    PositiveShearMeasure where
  mu := actualRingPressureCutMeasure majorana anti m ℓ
  finite := (isFiniteMeasure_iff _).2 (by
    rw [actual_ring_pressure_uncut_mass majorana anti m ℓ hm hℓ]
    exact ENNReal.ofReal_lt_top)
  minGap := 4*m^2
  gap_pos := by positivity
  gap := by
    apply Measure.ae_sum_iff.mpr
    intro n
    exact Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Ici).mpr
      (measured_ring_pressure_gap anti m ℓ n)) _

theorem actual_ring_pressure_moments_are_original_sums (majorana anti : Bool)
    (m ℓ : ℝ) (hm : 0<m) (hℓ : 0<ℓ) :
    let P := actualRingPressureCut majorana anti m ℓ hm hℓ
    P.mu.real univ=correspondingRingPressureImage majorana anti m ℓ hm ∧
    (∫ s,s⁻¹ ∂P.mu)=∑' n,measuredRingPressureWeight majorana anti m ℓ n/
      measuredRingPressurePairSq anti m ℓ n := by
  intro P
  have h := measured_ring_pressure_actual_hasSum majorana anti m ℓ hm hℓ
  have hp : 0≤correspondingRingPressureImage majorana anti m ℓ hm :=
    h.tsum_eq ▸ tsum_nonneg (measured_ring_pressure_weight_nonneg majorana anti m ℓ hm hℓ)
  constructor
  · unfold P actualRingPressureCut Measure.real
    rw [actual_ring_pressure_uncut_mass majorana anti m ℓ hm hℓ,ENNReal.toReal_ofReal hp]
  · unfold P actualRingPressureCut actualRingPressureCutMeasure
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro n
    rw [ENNReal.toReal_ofReal (measured_ring_pressure_weight_nonneg majorana anti m ℓ hm hℓ n),
      smul_eq_mul,div_eq_mul_inv]

theorem actual_loaded_ring_pressure_weights {I : Type*} [Fintype I] [DecidableEq I]
    (S : SpectralPort I) (c ℓ : ℝ) (hc : 0≤c) (hℓ : 0<ℓ) (i : I)
    (majorana anti : Bool) :
    let m := loadedKineticMass S c hc i
    let hm := loadedKineticMass_pos S c hc i
    let P := actualRingPressureCut majorana anti m ℓ hm hℓ
    P.mu.real univ=correspondingRingPressureImage majorana anti m ℓ hm ∧
      (∫ s,s⁻¹ ∂P.mu)=∑' n,measuredRingPressureWeight majorana anti m ℓ n/
        measuredRingPressurePairSq anti m ℓ n :=
  actual_ring_pressure_moments_are_original_sums majorana anti _ ℓ _ hℓ

#print axioms measured_ring_pressure_actual_hasSum
#print axioms actual_ring_pressure_moments_are_original_sums
#print axioms actual_loaded_ring_pressure_weights
end SAQG.Full.Dynamics.PressureShare
