import Dynamics.OrderPoleRadial
import Dynamics.OrderComplianceCalibration

/-! The same zero-frequency scale in the literal pole, actual
two-leg response, and literal compliance shift. Matching is not a
parameter chosen during the comparison. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem physical_pole_nu_zero_equal (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) :
    actualPoleRadial S c 0 = literalComplianceRadial S.dynamics c 0 := by
  unfold actualPoleRadial literalComplianceRadial
  simp only [mul_zero,add_zero]
  apply integral_congr_ae
  filter_upwards with u
  apply integral_congr_ae
  filter_upwards [ringTime_ae] with L hL
  rw [compressedPort_inv S.dynamics c L hc hL.le, guideF_matches S.dynamics L hL.le,inv_pow]

theorem physical_pole_pair_zero_equal (S : SpectralPort ι) (c d : ℝ)
    (hc : 0 ≤ c) (hd : 0 < d) (hg : ∀ i, d ≤ S.mass i^2) :
    actualPoleRadial S c 0 = (loadedFixedMeasure S c d hc hd hg).response 0 := by
  rw [actualPoleRadial_eq_time S c d 0 hc hd le_rfl hg,actualPolePairTime_zero,
    actualPairTime_eq_loaded S c d 0 hc hd le_rfl hg]

theorem physical_pair_nu_zero_equal (S : SpectralPort ι) (c d : ℝ)
    (hc : 0 ≤ c) (hd : 0 < d) (hg : ∀ i, d ≤ S.mass i^2) :
    (loadedFixedMeasure S c d hc hd hg).response 0 = literalComplianceRadial S.dynamics c 0 :=
  (physical_pole_pair_zero_equal S c d hc hd hg).symm.trans (physical_pole_nu_zero_equal S c hc)

#print axioms physical_pair_nu_zero_equal
end SAQG.Full.Dynamics
