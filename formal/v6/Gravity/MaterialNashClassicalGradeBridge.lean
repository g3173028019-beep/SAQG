import Gravity.MaterialNashActualTorus
import Gravity.MaterialNashTorusTameProduct

/-! Quantitative classical-to-Fourier grade bound for the physical
finite-jet estimates. At dimension four, eight additional classical
derivatives suffice, with a constant independent of the physical base
point or its perturbations. -/
noncomputable section
open Finset Function MeasureTheory UnitAddTorus
open scoped BigOperators Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {d : ℕ}
local notation "I" => Fin (d+1)
local notation "T" => Torus I
local notation "E" => Plane I
local notation "W" => Wave I

private theorem max_rate_for_classical_grade (n : W) (NZ : n≠0) :
    ∃ i : I, waveWeight n≤((d:ℝ)+2)*‖rate (n i)‖ := by
  obtain ⟨i,_,Hi⟩ := Finset.exists_max_image (Finset.univ : Finset I)
    (fun i => (n i).natAbs) Finset.univ_nonempty
  obtain ⟨j,J⟩ := Function.ne_iff.mp NZ
  have B : 1≤(n i).natAbs := (Int.natAbs_pos.2 J).trans_le (Hi _ (Finset.mem_univ j))
  have S : waveOrder n≤(d+1)*(n i).natAbs := by
    unfold waveOrder
    exact (Finset.sum_le_sum (fun _ hi=>Hi _ hi)).trans_eq (by simp)
  have S₁ : (waveOrder n:ℝ)≤((d:ℝ)+1)*(n i).natAbs := by exact_mod_cast S
  have B₁ : (1:ℝ)≤(n i).natAbs := by exact_mod_cast B
  refine ⟨i,?_⟩
  rw [waveWeight,SAQG.Gravity.Section27Fourier.norm_waveRate]
  have Q : (1:ℝ)≤2*Real.pi := by linarith [Real.pi_gt_three]
  calc
    _ ≤ ((d:ℝ)+2)*(n i).natAbs := by linarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right Q
        (Nat.cast_nonneg (n i).natAbs : (0:ℝ)≤_)

private def intProfile (z : ℤ) : ℝ :=
  1/(1+(z.natAbs:ℝ))^2

private theorem intProfile_nonneg (z : ℤ) : 0 ≤ intProfile z := by unfold intProfile; positivity

private theorem intProfile_summable : Summable intProfile := by
  have A : Summable (fun k : ℕ=>1/((k+1:ℕ):ℝ)^2) :=
    (summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_pow (p:=2)).2 (by decide))
  apply summable_int_iff_summable_nat_and_neg.2
  constructor
  · simpa only [intProfile,Int.natAbs_natCast,Nat.cast_add,Nat.cast_one,add_comm] using A
  · simpa only [intProfile,Int.natAbs_neg,Int.natAbs_natCast,Nat.cast_add,Nat.cast_one,add_comm] using A

private theorem summable_axis_profiles (q : ℕ) :
    Summable (fun n : Fin q→ℤ => ∏ j, intProfile (n j)) := by
  induction q with
  | zero => exact (hasSum_fintype _).summable
  | succ q ih =>
    have S := intProfile_summable.mul_of_nonneg ih intProfile_nonneg
      (fun n => Finset.prod_nonneg fun j _=>intProfile_nonneg (n j))
    let e : ℤ×(Fin q→ℤ) ≃ (Fin (q+1)→ℤ) := Fin.consEquiv (fun _=>ℤ)
    have L := S.comp_injective e.symm.injective
    change Summable (fun n : Fin (q+1)→ℤ=>intProfile (n 0)*∏ j : Fin q,intProfile (n j.succ)) at L
    simpa only [Fin.prod_univ_succ] using L

private theorem summable_weight_inverse :
    Summable (fun n : W => 1/waveWeight n^(2*(d+1))) := by
  apply (summable_axis_profiles (d+1)).of_nonneg_of_le (fun n=>by positivity [waveWeight_pos n])
  intro n
  have B (i : I) : 1+((n i).natAbs:ℝ) ≤ waveWeight n := by
    unfold waveWeight
    apply add_le_add_right
    exact_mod_cast (Finset.single_le_sum (fun j _=>Nat.zero_le ((n j).natAbs)) (Finset.mem_univ i))
  calc
    _ = ∏ i : I, 1/(waveWeight n)^2 := by
      simp only [Finset.prod_const,Finset.card_fin,div_pow,one_pow,← pow_mul]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _=>by positivity [waveWeight_pos n])
      (fun i _=>one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (B i) _))


def classicalToFourierConstant (d k : ℕ) : ℝ :=
  ((d:ℝ)+2)^(k+2*(d+1))*(∑' n : Wave (Fin (d+1)),1/waveWeight n^(2*(d+1)))

theorem classical_to_fourier_constant_nonnegative (d k : ℕ) :
    0≤classicalToFourierConstant d k := by
  unfold classicalToFourierConstant
  exact mul_nonneg (by positivity) (tsum_nonneg (fun n=>by positivity [waveWeight_pos n]))

private theorem coefficient_le_bound (f : C(T,ℂ)) (n : W) (B : ℝ)
    (H : ∀ z,‖f z‖≤B) : ‖coeffLin n f‖≤B := by
  have N : ‖f‖≤B := (ContinuousMap.norm_le_of_nonempty f).2 H
  have P : ‖coeffCLM n‖≤1 := by
    unfold coeffCLM
    apply LinearMap.mkContinuous_norm_le _ zero_le_one
  exact ((coeffCLM n).le_opNorm f).trans ((mul_le_mul_of_nonneg_right P (norm_nonneg f)).trans
    (by simpa only [one_mul] using N))

theorem actual_classical_grade_bounded_by_axis_jets (f : C(T,ℂ))
    (H : ContDiff ℝ ∞ (torusLift f)) (k : ℕ) (B : ℝ) (B₀ : 0≤B)
    (h₀ : ∀ x,‖torusLift f x‖≤B)
    (hm : ∀ (i : I) x,‖axisRepeat i (k+2*(d+1)) (torusLift f) x‖≤B) :
    torusGrade k f≤classicalToFourierConstant d k*B := by
  let F := torusLift f
  let P := actual_lift_periodic f
  let m := k+2*(d+1)
  let A : ℝ := (d:ℝ)+2
  have QQ : torusDescend F P H.continuous=f := by
    ext z
    exact congrArg f (torusWrap_torusRepresentative z)
  have A₀ : 1≤A := by dsimp [A]; linarith only [Nat.cast_nonneg (α:=ℝ) d]
  have h (n : W) : waveWeight n^m*‖coeffLin n f‖≤A^m*B := by
    by_cases N : n=0
    · subst n
      have Z : waveWeight (0:W)=1 := by simp [waveWeight,waveOrder]
      rw [Z,one_pow,one_mul]
      exact (coefficient_le_bound _ _ B (fun z=>by
        rw [←torusWrap_torusRepresentative z]; exact h₀ (torusRepresentative z))).trans
        (le_mul_of_one_le_left B₀ (one_le_pow₀ A₀))
    · obtain ⟨i,Bi⟩ := max_rate_for_classical_grade n N
      let g := repeatedTorusOutput F P H i m
      have U : ‖coeffLin n g‖≤B := coefficient_le_bound g n B (fun z=>hm i (torusRepresentative z))
      have V := actual_coeff_repeat F P H i m n
      rw [QQ] at V
      change coeffLin n g=_ at V
      rw [V,norm_mul,norm_pow] at U
      calc
        _ ≤ (A*‖rate (n i)‖)^m*‖coeffLin n f‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (waveWeight_pos n).le Bi _) (norm_nonneg _)
        _ = A^m*(‖rate (n i)‖^m*‖coeffLin n f‖) := by rw [mul_pow,mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left U (pow_nonneg (zero_le_one.trans A₀) _)
  have S := ((summable_weight_inverse (d:=d)).mul_left B).mul_left (A^m)
  have Fk := actual_classical_torus_has_all_spectral_grades f H k
  have Ine (n : W) : torusGradeTerm k f n≤A^m*(B*(1/waveWeight n^(2*(d+1)))) := by
    rw [←mul_assoc,←div_eq_mul_one_div]
    apply (le_div_iff₀ (pow_pos (waveWeight_pos n) _)).2
    rw [torusGradeTerm,mul_right_comm,←pow_add]
    exact h n
  calc
    _ ≤ ∑' n : W,A^m*(B*(1/waveWeight n^(2*(d+1)))) := Fk.tsum_le_tsum Ine S
    _ = _ := by unfold classicalToFourierConstant; rw [tsum_mul_left,tsum_mul_left]; unfold A m; ring

theorem actual_axis_repeat_is_iterated_spatial_jet (F : E→ℂ)
    (H : ContDiff ℝ ∞ F) (i : I) (k : ℕ) (x : E) :
    axisRepeat i k F x=iteratedFDeriv ℝ k F x (fun _=>Pi.single i 1) := by
  induction k generalizing x with
  | zero => rw [axisRepeat,iteratedFDeriv_zero_apply]
  | succ k IH =>
    simp only [axisRepeat,torusPartial]
    rw [show axisRepeat i k F=(fun x=>iteratedFDeriv ℝ k F x (fun _=>Pi.single i 1)) from funext IH]
    have D : DifferentiableAt ℝ (iteratedFDeriv ℝ k F) x :=
      (H.differentiable_iteratedFDeriv (by simp)).differentiableAt
    exact (D.iteratedFDeriv_succ_apply_left'
      (m:=fun _ : Fin (k+1)=>Pi.single i 1)).symm

theorem actual_classical_grade_bounded_by_iterated_jets (f : C(T,ℂ))
    (H : ContDiff ℝ ∞ (torusLift f)) (k : ℕ) (B : ℝ)
    (h₀ : ∀ x,‖torusLift f x‖≤B)
    (hm : ∀ x,‖iteratedFDeriv ℝ (k+2*(d+1)) (torusLift f) x‖≤B) :
    torusGrade k f≤classicalToFourierConstant d k*B := by
  refine actual_classical_grade_bounded_by_axis_jets f H k B
    ((norm_nonneg (torusLift f 0)).trans (h₀ 0)) h₀ (fun i x=>?_ )
  rw [actual_axis_repeat_is_iterated_spatial_jet _ H]
  apply (ContinuousMultilinearMap.le_opNorm _ _).trans
  have U : ‖(Pi.single i 1 : E)‖=1 := by rw [Pi.norm_single,norm_one]
  simpa only [U,Finset.prod_const_one,mul_one] using hm x

#print axioms classical_to_fourier_constant_nonnegative
#print axioms actual_classical_grade_bounded_by_axis_jets
#print axioms actual_axis_repeat_is_iterated_spatial_jet
#print axioms actual_classical_grade_bounded_by_iterated_jets
end SAQG.Sections.Gravity.MaterialNash
