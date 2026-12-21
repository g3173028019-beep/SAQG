import Release.ProfileThreshold
import Mathlib.Analysis.Complex.Basic

/-! Exact optical comparison for the one physical centre sector of rev:prob.
The optical readouts of the two channels are explicit hypotheses; this
lemma does not introduce a second incident sector or a crossed amplitude. -/
namespace SAQG.Release.RecordConversionProbability
open Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 850000

def sectorProbability (T V : ℂ) (w : ℝ) : ℝ :=
  4*(-T.im)*(Real.pi*w)/Complex.normSq (1+T*V)

theorem optical_gap (T V : ℂ) :
    Complex.normSq (1+T*V)-Complex.normSq (1+T*conj V)=4*(-T.im)*V.im := by
  rw [Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.conj_re,Complex.conj_im]
  ring

theorem optical_denominator_pos (T V : ℂ) (hT : T.im<0) (hV : 0<V.im) :
    0<Complex.normSq (1+T*V) := by
  have h := optical_gap T V
  have hP : 0<4*(-T.im)*V.im := mul_pos (mul_pos (by norm_num) (neg_pos.mpr hT)) hV
  linarith [Complex.normSq_nonneg (1+T*conj V)]

theorem sectorProbability_bounds (T V : ℂ) (w W : ℝ)
    (hT : T.im<0) (hW : 0<W) (hw : 0≤w) (hwW : w≤W)
    (hV : V.im=Real.pi*W) : 0≤sectorProbability T V w ∧ sectorProbability T V w≤1 := by
  have hd := optical_denominator_pos T V hT (by rw [hV]; positivity)
  constructor
  · unfold sectorProbability
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr hT.le))
      (mul_nonneg Real.pi_pos.le hw)) hd.le
  · unfold sectorProbability
    apply (div_le_one hd).2
    have hm : 4*(-T.im)*(Real.pi*w) ≤ 4*(-T.im)*V.im := by
      rw [hV]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwW Real.pi_pos.le)
        (mul_nonneg (by norm_num) (neg_nonneg.mpr hT.le))
    have hgap := optical_gap T V
    exact hm.trans (by linarith [Complex.normSq_nonneg (1+T*conj V)])

theorem true_profile_channel_ratio (T V : ℂ) (b F s : ℝ) (H : ℝ→ℝ)
    (hT : T.im<0) (hF : 0<F) (hs : 0<s) (hb : b<s) (hH : H s≠0)
    (hV : V.im=Real.pi*(ProfileThreshold.gravWeight F H s+ProfileThreshold.scalarWeight b F H s)) :
    sectorProbability T V (ProfileThreshold.scalarWeight b F H s) /
      sectorProbability T V (ProfileThreshold.gravWeight F H s) =
        (1-b/s)^((5:ℝ)/2)/18 := by
  have hP : 0<1-b/s := sub_pos.mpr ((div_lt_one hs).2 hb)
  have hg : 0<ProfileThreshold.gravWeight F H s := by
    unfold ProfileThreshold.gravWeight
    have := sq_pos_of_ne_zero hH
    positivity
  have hsw := ProfileThreshold.scalarWeight_rev_profiles b F H hs
  rw [max_eq_left hP.le] at hsw
  have hsc : 0≤ProfileThreshold.scalarWeight b F H s := by rw [hsw]; positivity
  have hv : 0<V.im := by rw [hV]; positivity
  have hd := optical_denominator_pos T V hT hv
  unfold sectorProbability
  rw [hsw,ProfileThreshold.gravWeight]
  field_simp [hT.ne, hF.ne', hH, hd.ne', Real.pi_ne_zero] <;> ring

#print axioms optical_gap
#print axioms sectorProbability_bounds
#print axioms true_profile_channel_ratio
end
end SAQG.Release.RecordConversionProbability
