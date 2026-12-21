import Gravity.MaterialNashTorusRapid

/-! True coordinate and mixed derivatives on arbitrary normalized
finite-dimensional tori, with one grade lost per classical derivative.
The source is the exact differentiated periodic lift of the same smooth
field, not an assigned Fourier multiplier. -/
noncomputable section
open UnitAddTorus Finset
open scoped BigOperators Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev SmoothTorusField (d : ℕ) :=
  {f : C(Torus (Fin (d+1)),ℂ) // ContDiff ℝ ∞ (torusLift f)}

def actualTorusAxis {d : ℕ} (i : Fin (d+1)) (f : SmoothTorusField d) :
    SmoothTorusField d := by
  let F := torusLift f.val
  let P := torusPartial_periodic F (actual_lift_periodic f.val) i
  let S := torusPartial_smooth F f.property i
  refine ⟨torusDescend (torusPartial F i) P S.continuous,?_⟩
  rw [actual_torus_descend_lift]
  exact S

theorem actual_torus_axis_lift {d : ℕ} (i : Fin (d+1)) (f : SmoothTorusField d) :
    torusLift (actualTorusAxis i f).val = torusPartial (torusLift f.val) i := by
  unfold actualTorusAxis
  rw [actual_torus_descend_lift]

theorem actual_torus_axis_coefficient {d : ℕ} (i : Fin (d+1))
    (f : SmoothTorusField d) (n : Wave (Fin (d+1))) :
    coeffLin n (actualTorusAxis i f).val = rate (n i) * coeffLin n f.val := by
  have E : torusDescend (torusLift f.val) (actual_lift_periodic f.val) f.property.continuous=f.val := by
    ext z
    exact congrArg f.val (torusWrap_torusRepresentative z)
  have D := actual_torus_fourier_derivative (torusLift f.val) (actual_lift_periodic f.val)
    f.property n i
  rw [E] at D
  exact D

private theorem integer_coordinate_le_waveWeight {d : ℕ} (i : Fin (d+1))
    (n : Wave (Fin (d+1))) : ((n i).natAbs:ℝ)≤waveWeight n := by
  have B : (n i).natAbs ≤ waveOrder n := by
    exact Finset.single_le_sum (fun j _=>Nat.zero_le (n j).natAbs) (Finset.mem_univ i)
  unfold waveWeight
  have H : ((n i).natAbs:ℝ)≤(waveOrder n:ℝ) := by exact_mod_cast B
  exact H.trans (le_add_of_nonneg_left zero_le_one)

theorem actual_torus_axis_grade_shift {d : ℕ} (f : SmoothTorusField d)
    (i : Fin (d+1)) (k : ℕ) :
    torusGrade k (actualTorusAxis i f).val ≤ (2*Real.pi)*torusGrade (k+1) f.val := by
  have S := actual_classical_torus_has_all_spectral_grades f.val f.property
  have DS := actual_classical_torus_has_all_spectral_grades (actualTorusAxis i f).val
    (actualTorusAxis i f).property
  unfold torusGrade
  rw [← tsum_mul_left]
  apply (DS k).tsum_le_tsum _ ((S (k+1)).mul_left _)
  intro n
  unfold torusGradeTerm
  rw [actual_torus_axis_coefficient,norm_mul,SAQG.Gravity.Section27Fourier.norm_waveRate,pow_succ]
  calc
    _ ≤ waveWeight n^k*((2*Real.pi*waveWeight n)*‖coeffLin n f.val‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (integer_coordinate_le_waveWeight i n) (by positivity [Real.pi_pos])) (norm_nonneg _))
        (pow_nonneg (waveWeight_pos n).le _)
    _ = _ := by ring

def actualTorusMixed {d : ℕ} : List (Fin (d+1))→SmoothTorusField d→SmoothTorusField d
  | [], f => f
  | i::is, f => actualTorusAxis i (actualTorusMixed is f)

def liftMixedPartial {d : ℕ} : List (Fin (d+1))→(Plane (Fin (d+1))→ℂ)→(Plane (Fin (d+1))→ℂ)
  | [], F => F
  | i::is, F => torusPartial (liftMixedPartial is F) i

theorem actual_torus_mixed_lift {d : ℕ} (f : SmoothTorusField d) (is : List (Fin (d+1))) :
    torusLift (actualTorusMixed is f).val=liftMixedPartial is (torusLift f.val) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change torusLift (actualTorusAxis i (actualTorusMixed is f)).val =
      torusPartial (liftMixedPartial is (torusLift f.val)) i
    rw [actual_torus_axis_lift,ih]

theorem actual_torus_mixed_grade_shift {d : ℕ} (f : SmoothTorusField d)
    (is : List (Fin (d+1))) (k : ℕ) :
    torusGrade k (actualTorusMixed is f).val ≤ (2*Real.pi)^is.length * torusGrade (k+is.length) f.val := by
  induction is generalizing k with
  | nil => simp [actualTorusMixed]
  | cons i is ih =>
    change torusGrade k (actualTorusAxis i (actualTorusMixed is f)).val ≤ _
    refine (actual_torus_axis_grade_shift (actualTorusMixed is f) i k).trans ?_
    calc
      _ ≤ (2*Real.pi)*((2*Real.pi)^is.length*torusGrade (k+1+is.length) f.val) :=
        mul_le_mul_of_nonneg_left (ih (k+1)) (by positivity [Real.pi_pos])
      _ = _ := by
        rw [List.length_cons,pow_succ',show k+1+is.length=k+(is.length+1) by omega]
        ring

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_axis_lift
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_axis_grade_shift
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_mixed_lift
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_mixed_grade_shift
