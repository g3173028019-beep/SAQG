import Gravity.Section27TorusPeriodicDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Actual quantitative decay of every Fourier coefficient on the
same smooth periodic profile. Summability uses a direct product of
one-dimensional p-series, avoiding any shell endpoint convention. -/
namespace SAQG.Gravity.Section27Fourier
open MeasureTheory Function Complex
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1800000

def weight (n : Wave) : ℝ := 1 + ((max (n 0).natAbs (n 1).natAbs : ℕ) : ℝ)

theorem weight_one_le (n : Wave) : 1≤weight n :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem weight_pos (n : Wave) : 0<weight n := zero_lt_one.trans_le (weight_one_le n)

def normL1 (F : Plane → ℂ) : ℝ :=
  ∫ z, ‖descend F z‖ ∂(Measure.pi fun _ : Fin 2 => oneHaar)

theorem normL1_nonneg (F : Plane → ℂ) : 0≤normL1 F :=
  integral_nonneg fun _=>norm_nonneg _

theorem norm_mode_apply (n : Wave) (z : Torus) : ‖UnitAddTorus.mFourier n z‖=1 := by
  simp [UnitAddTorus.mFourier,Circle.norm_coe]

theorem norm_coeff_le_normL1 (F : Plane → ℂ) (n : Wave) :
    ‖UnitAddTorus.mFourierCoeff (descend F) n‖ ≤ normL1 F := by
  unfold UnitAddTorus.mFourierCoeff normL1
  change ‖∫ z, UnitAddTorus.mFourier (-n) z • descend F z ∂(Measure.pi fun _ : Fin 2 => oneHaar)‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  change ‖UnitAddTorus.mFourier (-n) z • descend F z‖=‖descend F z‖
  rw [norm_smul,norm_mode_apply,one_mul]

def axisPower (i : Fin 2) : ℕ → (Plane → ℂ) → Plane → ℂ
  | 0, F => F
  | k+1, F => axisPartial (axisPower i k F) i

theorem axisPower_periodic_smooth (i : Fin 2) (k : ℕ) (F : Plane → ℂ)
    (P : LatticePeriodic F) (H : ContDiff ℝ ∞ F) :
    LatticePeriodic (axisPower i k F) ∧ ContDiff ℝ ∞ (axisPower i k F) := by
  induction k with
  | zero => exact ⟨P,H⟩
  | succ k ih => exact ⟨axisPartial_periodic _ ih.1 i,axisPartial_smooth _ ih.2 i⟩

theorem torusCoeff_axisPower (F : Plane → ℂ) (P : LatticePeriodic F)
    (H : ContDiff ℝ ∞ F) (i : Fin 2) (n : Wave) (k : ℕ) :
    UnitAddTorus.mFourierCoeff (descend (axisPower i k F)) n =
      (waveRate (n i))^k * UnitAddTorus.mFourierCoeff (descend F) n := by
  induction k with
  | zero => simp [axisPower]
  | succ k ih =>
    obtain ⟨P',H'⟩ := axisPower_periodic_smooth i k F P H
    change UnitAddTorus.mFourierCoeff (descend (axisPartial (axisPower i k F) i)) n = _
    rw [torusCoeff_axisPartial _ P' H',ih,pow_succ']
    ring

theorem real_abs_int (n : ℤ) : |(n:ℝ)|=(n.natAbs:ℝ) := by
  rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]

theorem norm_waveRate (n : ℤ) : ‖waveRate n‖= 2*Real.pi*(n.natAbs:ℝ) := by
  unfold waveRate
  rw [←Complex.ofReal_intCast]
  simp [Real.norm_eq_abs,abs_of_pos Real.pi_pos]

theorem weight_le_rate_major (n : Wave) (NZ : n≠0) :
    ∃ i : Fin 2, weight n≤ ‖waveRate (n i)‖ := by
  obtain ⟨j,J⟩ := Function.ne_iff.mp NZ
  have G : 0 < (n j).natAbs := Int.natAbs_pos.2 J
  have E : 1≤ ((max (n 0).natAbs (n 1).natAbs : ℕ) : ℝ) := by
    have r : 1≤max (n 0).natAbs (n 1).natAbs := by
      have K : 1≤(n j).natAbs := G
      fin_cases j
      · exact K.trans (le_max_left _ _)
      · exact K.trans (le_max_right _ _)
    exact_mod_cast r
  obtain A|A := le_total (n 0).natAbs (n 1).natAbs
  · refine ⟨1,?_⟩
    rw [weight,max_eq_right A,norm_waveRate]
    rw [max_eq_right A] at E
    have M := mul_nonneg (sub_nonneg.2 Real.pi_gt_three.le) (Nat.cast_nonneg ((n 1).natAbs) : _)
    nlinarith
  · refine ⟨0,?_⟩
    rw [weight,max_eq_left A,norm_waveRate]
    rw [max_eq_left A] at E
    have M := mul_nonneg (sub_nonneg.2 Real.pi_gt_three.le) (Nat.cast_nonneg ((n 0).natAbs) : _)
    nlinarith

/-- For every k the actual coefficient has a uniform polynomial
weight bound, proved with the actual kth partial and exact multiplier. -/
theorem actual_fourier_rapid_decay (F : Plane → ℂ) (P : LatticePeriodic F) (H : ContDiff ℝ ∞ F)
    (k : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ n : Wave,
      weight n ^ k * ‖UnitAddTorus.mFourierCoeff (descend F) n‖ ≤ C := by
  let C := normL1 F + (normL1 (axisPower 0 k F) + normL1 (axisPower 1 k F))
  have Q (i : Fin 2) : normL1 (axisPower i k F)≤C := by
    have N := normL1_nonneg F
    have A := normL1_nonneg (axisPower 0 k F)
    have B := normL1_nonneg (axisPower 1 k F)
    fin_cases i
    · change normL1 (axisPower 0 k F)≤C
      unfold C
      linarith only [N,B]
    · change normL1 (axisPower 1 k F)≤C
      unfold C
      linarith only [N,A]
  refine ⟨C,by unfold C; positivity [normL1_nonneg F,normL1_nonneg (axisPower 0 k F),
    normL1_nonneg (axisPower 1 k F)],?_⟩
  intro n
  by_cases NZ : n=0
  · subst n
    have E : weight (0:Wave)=1 := by simp [weight]
    rw [E,one_pow,one_mul]
    exact (norm_coeff_le_normL1 F 0).trans
      (by unfold C; linarith [normL1_nonneg (axisPower 0 k F),normL1_nonneg (axisPower 1 k F)])
  · obtain ⟨i,I⟩ := weight_le_rate_major n NZ
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_pos n).le I k) (norm_nonneg _)).trans
    have B := norm_coeff_le_normL1 (axisPower i k F) n
    rw [torusCoeff_axisPower F P H i n k,norm_mul,norm_pow] at B
    exact B.trans (Q i)

private def axisMajor (z : ℤ) : ℝ := 1/(1+(z.natAbs:ℝ))^2

private theorem axisMajor_nonneg (z : ℤ) : 0≤axisMajor z := by unfold axisMajor; positivity

private theorem summable_axisMajor : Summable axisMajor := by
  have A : Summable (fun k : ℕ=>1/((k+1:ℕ):ℝ)^2) :=
    (summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_pow (p:=2)).2 (by decide))
  apply summable_int_iff_summable_nat_and_neg.2
  constructor
  · simpa only [axisMajor,Int.natAbs_natCast,Nat.cast_add,Nat.cast_one,add_comm] using A
  · simpa only [axisMajor,Int.natAbs_neg,Int.natAbs_natCast,Nat.cast_add,Nat.cast_one,add_comm] using A

/-- A product p-series bounds the required two-dimensional reciprocal
weight. The product proof is equivalent to, but avoids, lattice shell
enumeration. -/
theorem summable_weight_reciprocal : Summable (fun n : Wave=>1/(weight n)^4) := by
  have S₀ := summable_axisMajor.mul_of_nonneg summable_axisMajor axisMajor_nonneg axisMajor_nonneg
  have S := S₀.comp_injective (finTwoArrowEquiv ℤ).injective
  change Summable (fun n : Wave=>axisMajor (n 0)*axisMajor (n 1)) at S
  apply Summable.of_nonneg_of_le (fun n=>by positivity [weight_pos n]) _ S
  intro n
  have L₀ : 1+(n 0).natAbs≤ (1+(max (n 0).natAbs (n 1).natAbs)) :=
    Nat.add_le_add_left (le_max_left _ _) _
  have L₁ : 1+(n 1).natAbs≤ (1+(max (n 0).natAbs (n 1).natAbs)) :=
    Nat.add_le_add_left (le_max_right _ _) _
  have A₀ : 1+(n 0).natAbs≤weight n := by
    unfold weight
    exact_mod_cast L₀
  have A₁ : 1+(n 1).natAbs≤weight n := by
    unfold weight
    exact_mod_cast L₁
  have Z₀ : (0:ℝ)<1+(n 0).natAbs := by positivity
  have Z₁ : (0:ℝ)<1+(n 1).natAbs := by positivity
  have R := mul_le_mul (pow_le_pow_left₀ Z₀.le A₀ 2) (pow_le_pow_left₀ Z₁.le A₁ 2)
    (sq_nonneg _) (sq_nonneg _)
  rw [show weight n ^ 2 * weight n ^ 2=weight n^4 by ring] at R
  unfold axisMajor
  rw [one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by positivity) R

theorem actual_fourier_weighted_summable (F : Plane → ℂ) (P : LatticePeriodic F)
    (H : ContDiff ℝ ∞ F) (k : ℕ) :
    Summable (fun n : Wave=>weight n^k * ‖UnitAddTorus.mFourierCoeff (descend F) n‖) := by
  obtain ⟨C,C0,B⟩ := actual_fourier_rapid_decay F P H (k+4)
  apply Summable.of_nonneg_of_le (fun n=>by positivity [weight_pos n]) _
    (summable_weight_reciprocal.mul_left C)
  intro n
  rw [← div_eq_mul_one_div]
  apply (le_div_iff₀ (pow_pos (weight_pos n) _)).2
  calc
    _ = weight n^(k+4)*‖UnitAddTorus.mFourierCoeff (descend F) n‖ := by rw [pow_add]; ring
    _ ≤ C := B n

#print axioms torusCoeff_axisPower
#print axioms actual_fourier_rapid_decay
#print axioms summable_weight_reciprocal
#print axioms actual_fourier_weighted_summable

end
end SAQG.Gravity.Section27Fourier
