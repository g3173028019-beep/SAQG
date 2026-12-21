import Dynamics.RingKineticImage

/-! Formal starting premise: a fixed proper mass and coordinate
circle, with scalar and Majorana transition weights from len:axial.
We connect those exact finite-ring mode sums, without another
regulator, to the verified normalized K1/K2 images. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
namespace SAQG.Full.Dynamics

def kineticModeEnergy (m k : ℝ) : ℝ := Real.sqrt (k^2+m^2)
def kineticScalarMode (m k : ℝ) : ℝ := m^4/(8*(kineticModeEnergy m k)^5)
def kineticMajoranaMode (m k : ℝ) : ℝ := m^2*k^2/(8*(kineticModeEnergy m k)^5)
def kineticPairMode (m k : ℝ) : ℝ := m^2/(8*(kineticModeEnergy m k)^3)

theorem kineticScalarMode_pos (m k : ℝ) (hm : 0 < m) : 0 < kineticScalarMode m k := by
  have hE : 0 < kineticModeEnergy m k :=
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hm _))
  unfold kineticScalarMode
  positivity

theorem kineticMajoranaMode_nonneg (m k : ℝ) : 0 ≤ kineticMajoranaMode m k := by
  unfold kineticMajoranaMode kineticModeEnergy
  positivity

theorem kineticPairMode_split (m k : ℝ) (hm : 0 < m) :
    kineticPairMode m k = kineticScalarMode m k+kineticMajoranaMode m k := by
  have hE : 0 < kineticModeEnergy m k :=
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hm _))
  have hs : kineticModeEnergy m k ^2 = k^2+m^2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold kineticPairMode kineticScalarMode kineticMajoranaMode
  rw [← add_div]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  rw [show kineticModeEnergy m k^5 = kineticModeEnergy m k^3*kineticModeEnergy m k^2 by ring,hs]
  ring

private theorem sqrt_pow_eq_rpow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt x^n = x^((1/2:ℝ)*(n:ℝ)) := by
  rw [Real.sqrt_eq_rpow,Real.rpow_mul hx,Real.rpow_natCast]

private theorem kineticGamma_threeHalf : Real.Gamma (3/2) = Real.sqrt Real.pi/2 := by
  rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  ring

private theorem kineticGamma_fiveHalf : Real.Gamma (5/2) = 3*Real.sqrt Real.pi/4 := by
  rw [show (5/2:ℝ)=3/2+1 by norm_num,Real.Gamma_add_one (by norm_num),kineticGamma_threeHalf]
  ring

theorem kineticPairMode_proper (m k : ℝ) (hm : 0 < m) :
    kineticPairMode m k = (m^2/(4*Real.sqrt Real.pi)) *
      (∫ t, Real.sqrt t*Real.exp (-(k^2+m^2)*t) ∂ringTime) := by
  let y := k^2+m^2
  have hy : 0 < y := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hm _)
  have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=3/2) (r:=y) (by norm_num) hy
  rw [show (3/2:ℝ)-1=1/2 by norm_num,show (1/y:ℝ)=y⁻¹ by ring,
    Real.inv_rpow hy.le,kineticGamma_threeHalf] at H
  have hH : (∫ t : ℝ in Ioi 0, Real.sqrt t*Real.exp (-y*t)) =
      (∫ t : ℝ in Ioi 0, t^(1/2:ℝ)*Real.exp (-(y*t))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [neg_mul,Real.sqrt_eq_rpow]
  change m^2/(8*Real.sqrt y^3) = (m^2/(4*Real.sqrt Real.pi)) *
      (∫ t : ℝ in Ioi 0, Real.sqrt t*Real.exp (-y*t))
  rw [hH,H,sqrt_pow_eq_rpow y hy.le]
  norm_num
  have hne : y^(3/2:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  field_simp [hne,(Real.sqrt_pos.2 Real.pi_pos).ne'] <;> ring

theorem kineticScalarMode_proper (m k : ℝ) (hm : 0 < m) :
    kineticScalarMode m k = (m^4/(6*Real.sqrt Real.pi)) *
      (∫ t, Real.sqrt t*t*Real.exp (-(k^2+m^2)*t) ∂ringTime) := by
  let y := k^2+m^2
  have hy : 0 < y := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hm _)
  have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=5/2) (r:=y) (by norm_num) hy
  rw [show (5/2:ℝ)-1=3/2 by norm_num,one_div,Real.inv_rpow hy.le,kineticGamma_fiveHalf] at H
  have hH : (∫ t : ℝ in Ioi 0, Real.sqrt t*t*Real.exp (-y*t)) =
      (∫ t : ℝ in Ioi 0, t^(3/2:ℝ)*Real.exp (-(y*t))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    dsimp only
    rw [neg_mul,Real.sqrt_eq_rpow,show (3/2:ℝ)=1/2+1 by norm_num,
      Real.rpow_add ht',Real.rpow_one]
  change m^4/(8*Real.sqrt y^5) = (m^4/(6*Real.sqrt Real.pi)) *
      (∫ t : ℝ in Ioi 0, Real.sqrt t*t*Real.exp (-y*t))
  rw [hH,H,sqrt_pow_eq_rpow y hy.le]
  norm_num
  have hne : y^(5/2:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  field_simp [hne,(Real.sqrt_pos.2 Real.pi_pos).ne'] <;> ring

def kineticPairRing (m : ℝ) (hm : 0 < m) (θ l : ℝ) : ℝ :=
  m^2*ringImageEnergy (kineticPairHeat m hm) θ l

def kineticScalarRing (m : ℝ) (hm : 0 < m) (θ l : ℝ) : ℝ :=
  (2*m^4/3)*ringImageEnergy (kineticScalarHeat m hm) θ l

def kineticMajoranaRing (m : ℝ) (hm : 0 < m) (θ l : ℝ) : ℝ :=
  kineticPairRing m hm θ l-kineticScalarRing m hm θ l

theorem kineticPair_periodic_hasSum (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    HasSum (fun n : ℤ => l⁻¹*kineticPairMode m (periodicAxialMomentum l n))
      (kineticPairRing m hm 0 l) := by
  let P := kineticPairHeat m hm
  obtain ⟨hs,h⟩ := periodicDirect_integrals_uncut P l hl
  have H := (h ▸ hs.hasSum : HasSum _ (ringImageEnergy P 0 l)).mul_left (m^2)
  convert H using 1
  · funext n
    rw [kineticPairMode_proper m _ hm,← integral_const_mul,← integral_const_mul,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    unfold periodicDirectBody P kineticPairHeat pointRingHeat
    dsimp only
    rw [show -(periodicAxialMomentum l n^2+m^2)*t =
      -m^2*t + -t*periodicAxialMomentum l n^2 by ring,Real.exp_add]
    field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne',hl.ne'] <;> ring
  · rfl

theorem kineticScalar_periodic_hasSum (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    HasSum (fun n : ℤ => l⁻¹*kineticScalarMode m (periodicAxialMomentum l n))
      (kineticScalarRing m hm 0 l) := by
  let P := kineticScalarHeat m hm
  obtain ⟨hs,h⟩ := periodicDirect_integrals_uncut P l hl
  have H := (h ▸ hs.hasSum : HasSum _ (ringImageEnergy P 0 l)).mul_left (2*m^4/3)
  convert H using 1
  · funext n
    rw [kineticScalarMode_proper m _ hm,← integral_const_mul,← integral_const_mul,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    unfold periodicDirectBody P kineticScalarHeat
    dsimp only
    rw [show -(periodicAxialMomentum l n^2+m^2)*t =
      -m^2*t + -t*periodicAxialMomentum l n^2 by ring,Real.exp_add]
    field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne',hl.ne'] <;> ring
  · rfl

theorem kineticMajorana_periodic_hasSum (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    HasSum (fun n : ℤ => l⁻¹*kineticMajoranaMode m (periodicAxialMomentum l n))
      (kineticMajoranaRing m hm 0 l) := by
  have H := (kineticPair_periodic_hasSum m l hm hl).sub (kineticScalar_periodic_hasSum m l hm hl)
  convert H using 1
  · funext n
    simp only [kineticPairMode_split _ _ hm]
    ring
  · rfl

#print axioms kineticPair_periodic_hasSum
#print axioms kineticScalar_periodic_hasSum
#print axioms kineticMajorana_periodic_hasSum
end SAQG.Full.Dynamics
