import Dynamics.RingKineticAnti
import Dynamics.RingSeamMinimum

/-! Sign of the pure-geometry subtracted paired kinetic correction
on the actual single-proper-mass weak-load quartet. This is not a
sign for either species separately, the full material inertia, or
the second variation of the elastic/gravitational potential. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SAQG.Full.Dynamics

private theorem weakRadius_mass_bound (m l t : ℝ) (w : ℤ)
    (hm : 0 < m) (ht : 0 < t) :
    |(w:ℝ)| *l*m ≤ m^2*t+ringRadius w l t := by
  have hEq :
      (m*t-|(w:ℝ)| *l/2)^2/t = m^2*t-|(w:ℝ)| *l*m+ringRadius w l t := by
    have hsq : |(w:ℝ)|^2 = (w:ℝ)^2 := sq_abs _
    rw [show (m*t-|(w:ℝ)| *l/2)^2 =
      (m*t)^2-m*t*|(w:ℝ)| *l+|(w:ℝ)|^2*l^2/4 by ring,hsq]
    unfold ringRadius
    field_simp [ht.ne']
  have h : 0 ≤ (m*t-|(w:ℝ)| *l/2)^2/t := by positivity
  linarith

private theorem weakRingRadius_double (w : ℤ) (l t : ℝ) :
    ringRadius w (2*l) (2*t) = 2*ringRadius w l t := by
  unfold ringRadius
  ring

theorem weakPairImage_double_le (m l : ℝ) (w : ℤ) (hm : 0 < m) (hl : 0 < l) :
    let P := kineticPairHeat m hm
    ringImage P w (2*l) ≤ (2*Real.exp (-|(w:ℝ)| *l*m))*ringImage P w l := by
  intro P
  have hscale : ringImage P w (2*l) = 2*∫ t, ringImageBody P w (2*l) (2*t) ∂ringTime := by
    unfold ringImage ringTime
    simpa only [smul_eq_mul,mul_zero] using
      (integral_comp_mul_left_Ioi' (ringImageBody P w (2*l)) 0 (by norm_num : (0:ℝ)<2)).symm
  rw [hscale,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold ringImage
  rw [← integral_const_mul]
  have hi : Integrable (fun t => ringImageBody P w (2*l) (2*t)) ringTime := by
    have H := (integrableOn_Ioi_comp_mul_left_iff (ringImageBody P w (2*l)) 0
      (by norm_num : (0:ℝ)<2)).2
    exact H (by simpa only [mul_zero,ringTime,IntegrableOn] using ringImageBody_integrable P w (2*l) (by positivity))
  apply integral_mono_ae hi ((ringImageBody_integrable P w l hl).const_mul _)
  filter_upwards [ringTime_ae] with t ht
  unfold ringImageBody P kineticPairHeat pointRingHeat
  dsimp only
  rw [weakRingRadius_double]
  have hE : Real.exp (-(m^2*t+ringRadius w l t)) ≤ Real.exp (-|(w:ℝ)| *l*m) := by
    apply Real.exp_le_exp.2
    linarith [weakRadius_mass_bound m l t w hm ht]
  calc
    _ = (Real.exp (-m^2*t)*Real.exp (-ringRadius w l t))*Real.exp (-(m^2*t+ringRadius w l t)) := by
      simp only [← Real.exp_add]
      apply congrArg Real.exp
      ring
    _ ≤ (Real.exp (-m^2*t)*Real.exp (-ringRadius w l t))*Real.exp (-|(w:ℝ)| *l*m) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := mul_comm _ _

private theorem weakWinding_abs_floor (w : ℤ) (hw : w ≠ 0) : 1 ≤ |(w:ℝ)| := by
  have h : (1:ℤ) ≤ |w| := by
    rcases lt_or_gt_of_ne hw with hw' | hw'
    · rw [abs_of_neg hw']; omega
    · rw [abs_of_pos hw']; omega
  exact_mod_cast h

theorem weakPairExcess_double_le (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    let P := kineticPairHeat m hm
    periodicImageExcess P (2*l) ≤ (2*Real.exp (-l*m))*periodicImageExcess P l := by
  intro P
  let C := 2*Real.exp (-l*m)
  have hs := nonzeroRingImage_summable P (2*l) (by positivity)
  have hs' := (nonzeroRingImage_summable P l hl).mul_left C
  have H (w : ℤ) : nonzeroRingImage P (2*l) w ≤ C*nonzeroRingImage P l w := by
    by_cases hw : w=0
    · simp [nonzeroRingImage,hw]
    simp only [nonzeroRingImage,ite_eq_right hw,C]
    refine (weakPairImage_double_le m l w hm hl).trans ?_
    have h := mul_le_mul_of_nonneg_right (weakWinding_abs_floor w hw)
      (show 0 ≤ l*m by positivity)
    have hE : Real.exp (-|(w:ℝ)| *l*m) ≤ Real.exp (-l*m) := Real.exp_le_exp.2 (by nlinarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤2))
      (ringImage_pos P w l hl).le
  have h := hs.tsum_le_tsum H hs'
  rw [tsum_mul_left] at h
  unfold periodicImageExcess
  change _ ≤ C*((8*Real.pi)⁻¹ * ∑' w, nonzeroRingImage P l w)
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem weakQuartet_below_infinite (m l : ℝ) (hm : 0 < m) (hl : 0 < l)
    (hL : Real.log 6/m < l) :
    seamMeanDensity (kineticPairHeat m hm) l < infiniteRingDensity (kineticPairHeat m hm) := by
  let P := kineticPairHeat m hm
  have hA := weakPairExcess_double_le m l hm hl
  change periodicImageExcess P (2*l) ≤ (2*Real.exp (-l*m))*periodicImageExcess P l at hA
  have hlog := (div_lt_iff₀ hm).1 hL
  have hE : Real.exp (-l*m) < 1/6 := by
    have h := Real.exp_lt_exp.2 (show -l*m < -Real.log 6 by linarith)
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<6)] at h
    simpa only [one_div] using h
  have hI := periodicImageExcess_pos P l hl
  have hB := mul_lt_mul_of_pos_right hE hI
  change seamMeanDensity P l < infiniteRingDensity P
  rw [seamMeanDensity_doubled_excess P l hl]
  linarith

theorem weakQuartet_short_lower_bound (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    (kineticPairMode m 0/m^2)/(4*l) ≤ seamMeanDensity (kineticPairHeat m hm) l := by
  let P := kineticPairHeat m hm
  have hp := kineticPair_periodic_hasSum m l hm hl
  have hπ := kineticPair_antiperiodic_hasSum m l hm hl
  have hnon (k : ℝ) : 0 ≤ kineticPairMode m k := by
    rw [kineticPairMode_split m k hm]
    exact add_nonneg (kineticScalarMode_pos m k hm).le (kineticMajoranaMode_nonneg m k)
  have hposπ : 0 ≤ kineticPairRing m hm Real.pi l := by
    rw [← hπ.tsum_eq]
    exact tsum_nonneg (fun _ => mul_nonneg (inv_nonneg.2 hl.le) (hnon _))
  have hzero := hp.summable.le_tsum (0:ℤ)
    (fun n _ => mul_nonneg (inv_nonneg.2 hl.le) (hnon (periodicAxialMomentum l n)))
  rw [hp.tsum_eq,show periodicAxialMomentum l 0=0 by simp [periodicAxialMomentum]] at hzero
  have hM : 0 < m^2 := pow_pos hm _
  have hp' : (kineticPairMode m 0/m^2)/l ≤ ringImageEnergy P 0 l := by
    rw [show (kineticPairMode m 0/m^2)/l=(l⁻¹*kineticPairMode m 0)/m^2 by ring]
    apply (div_le_iff₀ hM).2
    change l⁻¹*kineticPairMode m 0 ≤ ringImageEnergy P 0 l*m^2
    simpa only [kineticPairRing,P,mul_comm (m^2)] using hzero
  have hπ' : 0 ≤ ringImageEnergy P Real.pi l :=
    by
      change 0 ≤ (m^2)*ringImageEnergy P Real.pi l at hposπ
      exact nonneg_of_mul_nonneg_right hposπ hM
  change (kineticPairMode m 0/m^2)/(4*l) ≤ seamMeanDensity P l
  unfold seamMeanDensity
  rw [show (kineticPairMode m 0/m^2)/(4*l) = ((kineticPairMode m 0/m^2)/l)/4 by ring]
  linarith

theorem weakQuartet_global_minimum (m : ℝ) (hm : 0 < m) :
    let P := kineticPairHeat m hm
    ∃ l₀ > 0, (∀ l > 0, seamMeanDensity P l₀ ≤ seamMeanDensity P l) ∧
      seamMeanDensity P l₀ < infiniteRingDensity P := by
  intro P
  let L := Real.log 6/m+1
  have hL' : Real.log 6/m < L := by unfold L; linarith
  have hL : 0 < L := by
    have hlog : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    unfold L
    positivity
  have hbelow : seamMeanDensity P L < infiniteRingDensity P := weakQuartet_below_infinite m L hm hL hL'
  let j := kineticPairMode m 0/m^2
  let B := |seamMeanDensity P L|+1
  let e := min L (j/(4*B))
  have hj : 0 < j := by
    unfold j
    rw [kineticPairMode_split m 0 hm]
    exact div_pos (add_pos_of_pos_of_nonneg (kineticScalarMode_pos m 0 hm)
      (kineticMajoranaMode_nonneg m 0)) (pow_pos hm _)
  have hB : 0 < B := by unfold B; positivity
  have he : 0 < e := lt_min hL (by positivity)
  have heL : e ≤ L := min_le_left _ _
  have hShort (l : ℝ) (hl : 0 < l) (hle : l < e) :
      seamMeanDensity P L < seamMeanDensity P l := by
    have hlB := (lt_div_iff₀ (show 0 < 4*B by positivity)).1 (hle.trans_le (min_le_right _ _))
    have H : B < j/(4*l) := (lt_div_iff₀ (show 0 < 4*l by positivity)).2 (by nlinarith)
    have hB' : seamMeanDensity P L < B := by unfold B; linarith [le_abs_self (seamMeanDensity P L)]
    exact hB'.trans_le (H.le.trans (weakQuartet_short_lower_bound m l hm hl))
  have hTail : ∀ᶠ l in atTop, seamMeanDensity P L < seamMeanDensity P l :=
    (seamMeanDensity_atTop P).eventually (lt_mem_nhds hbelow)
  obtain ⟨R',hR'⟩ := eventually_atTop.1 hTail
  let R := max L R'
  have hLR : L ≤ R := le_max_left _ _
  have hCont : ContinuousOn (seamMeanDensity P) (Icc e R) := by
    intro l hl
    exact (seamMeanDensity_hasDeriv P l (he.trans_le hl.1)).continuousAt.continuousWithinAt
  obtain ⟨l₀,hl₀,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨L,⟨heL,hLR⟩⟩ hCont
  have hl₀' : 0 < l₀ := he.trans_le hl₀.1
  have hAtL : seamMeanDensity P l₀ ≤ seamMeanDensity P L := hmin ⟨heL,hLR⟩
  have hglobal (l : ℝ) (hl : 0 < l) : seamMeanDensity P l₀ ≤ seamMeanDensity P l := by
    by_cases E : l < e
    · exact hAtL.trans (hShort l hl E).le
    by_cases Rb : l ≤ R
    · exact hmin ⟨le_of_not_gt E,Rb⟩
    exact hAtL.trans (hR' l ((le_max_right _ _).trans (le_of_not_ge Rb))).le
  exact ⟨l₀,hl₀',hglobal,hAtL.trans_lt hbelow⟩

def weakQuartetPairedCorrection (m : ℝ) (hm : 0 < m) (l : ℝ) : ℝ :=
  (kineticPairRing m hm 0 l+3*kineticPairRing m hm Real.pi l)/4-1/(8*Real.pi)

theorem weakQuartetPairedCorrection_exact (m : ℝ) (hm : 0 < m) (l : ℝ) :
    weakQuartetPairedCorrection m hm l = m^2 *
      (seamMeanDensity (kineticPairHeat m hm) l-infiniteRingDensity (kineticPairHeat m hm)) := by
  have h0 : m^2*infiniteRingDensity (kineticPairHeat m hm) = kineticPairImage m hm 0 0 := by
    unfold infiniteRingDensity kineticPairImage ringImage ringImageBody ringRadius
    simp only [Int.cast_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,neg_zero,Real.exp_zero,mul_one]
    ring
  rw [kineticPairImage_zero] at h0
  unfold weakQuartetPairedCorrection kineticPairRing seamMeanDensity
  rw [← h0]
  ring

theorem weakQuartetPairedCorrection_negative_at_min (m l₀ : ℝ) (hm : 0 < m)
    (hMin : ∀ l > 0, seamMeanDensity (kineticPairHeat m hm) l₀ ≤ seamMeanDensity (kineticPairHeat m hm) l) :
    weakQuartetPairedCorrection m hm l₀ < 0 := by
  let L := Real.log 6/m+1
  have hL' : Real.log 6/m < L := by unfold L; linarith
  have hL : 0 < L := by
    have hlog : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    unfold L
    positivity
  rw [weakQuartetPairedCorrection_exact]
  exact mul_neg_of_pos_of_neg (pow_pos hm _)
    (sub_neg.2 ((hMin L hL).trans_lt (weakQuartet_below_infinite m L hm hL hL')))

#print axioms weakQuartet_global_minimum
#print axioms weakQuartetPairedCorrection_negative_at_min
end SAQG.Full.Dynamics
