import Gravity.MaterialNashTorusFourierDeriv
import Gravity.Section27TorusFourierDecay

/-! Every genuinely C∞ pulled-back torus function has finite spectral
grades. Quantitative decay uses actual repeated Fourier integration
by parts. Product p-series make every required weight summable. -/
noncomputable section
open Finset Function MeasureTheory UnitAddTorus
open scoped BigOperators Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1500000

local instance nashRapidCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance nashRapidCircleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev rate := SAQG.Gravity.Section27Fourier.waveRate
variable {d : ℕ}
local notation "I" => Fin (d+1)
local notation "T" => Torus I
local notation "E" => Plane I
local notation "W" => Wave I

def axisRepeat (i : I) : ℕ → (E→ℂ) → (E→ℂ)
  | 0,F => F
  | k+1,F => torusPartial (axisRepeat i k F) i

theorem axisRepeat_regular (F : E→ℂ) (P : TorusPeriodic F) (H : ContDiff ℝ ∞ F)
    (i : I) (k : ℕ) :
    TorusPeriodic (axisRepeat i k F) ∧ ContDiff ℝ ∞ (axisRepeat i k F) := by
  induction k with
  | zero => exact ⟨P,H⟩
  | succ n ih => exact ⟨torusPartial_periodic _ ih.1 i,torusPartial_smooth _ ih.2 i⟩

def repeatedTorusOutput (F : E→ℂ) (P : TorusPeriodic F) (H : ContDiff ℝ ∞ F)
    (i : I) (k : ℕ) : C(T,ℂ) :=
  torusDescend (axisRepeat i k F) (axisRepeat_regular F P H i k).1
    (axisRepeat_regular F P H i k).2.continuous

theorem actual_coeff_repeat (F : E→ℂ) (P : TorusPeriodic F) (H : ContDiff ℝ ∞ F)
    (i : I) (k : ℕ) (n : W) :
    coeffLin n (repeatedTorusOutput F P H i k) =
      (rate (n i))^k*coeffLin n (torusDescend F P H.continuous) := by
  induction k with
  | zero => simp [repeatedTorusOutput,axisRepeat]
  | succ k ih =>
    obtain ⟨P',H'⟩ := axisRepeat_regular F P H i k
    have V := actual_torus_fourier_derivative (axisRepeat i k F) P' H' n i
    change coeffLin n (repeatedTorusOutput F P H i (k+1)) =
      rate (n i)*coeffLin n (repeatedTorusOutput F P H i k) at V
    rw [V,ih,pow_succ']
    ring

private theorem coeff_le_normIntegral (f : C(T,ℂ)) (n : W) :
    ‖coeffLin n f‖≤∫ z,‖f z‖ := by
  change ‖∫ z, mFourier (-n) z • f z‖≤_
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with z
  have QQ : ‖mFourier (-n) z‖=1 := by simp [mFourier,Circle.norm_coe]
  rw [norm_smul,QQ,one_mul]

private theorem weight_le_max_rate (n : W) (NZ : n≠0) :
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

theorem actual_classical_fourier_decay (F : E→ℂ) (P : TorusPeriodic F)
    (H : ContDiff ℝ ∞ F) (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : W,
      waveWeight n^k* ‖coeffLin n (torusDescend F P H.continuous)‖≤C := by
  let f := torusDescend F P H.continuous
  let g := fun i : I => repeatedTorusOutput F P H i k
  let L := (∫ z,‖f z‖)+(∑ i : I, ∫ z,‖g i z‖)
  have L0 : 0≤L := add_nonneg (integral_nonneg fun _=>norm_nonneg _)
    (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>norm_nonneg _)
  have Lf : (∫ z,‖f z‖)≤L :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>norm_nonneg _)
  have Lg (i : I) : (∫ z,‖g i z‖)≤L := by
    apply (Finset.single_le_sum (fun j _=>integral_nonneg fun z=>norm_nonneg (g j z))
      (Finset.mem_univ i)).trans
    exact le_add_of_nonneg_left (integral_nonneg fun _=>norm_nonneg _)
  let A : ℝ := (d:ℝ)+2
  have A1 : 1≤A := by dsimp [A]; have := Nat.cast_nonneg (α:=ℝ) d; linarith
  refine ⟨A^k*L,mul_nonneg (by positivity) L0,fun n=>?_⟩
  change _ * ‖coeffLin n f‖ ≤ _
  by_cases NZ : n=0
  · subst n
    have Z : waveWeight (0:W)=1 := by simp [waveWeight,waveOrder]
    rw [Z,one_pow,one_mul]
    apply ((coeff_le_normIntegral f 0).trans Lf).trans
    exact le_mul_of_one_le_left L0 (one_le_pow₀ A1)
  · obtain ⟨i,B⟩ := weight_le_max_rate n NZ
    have D := (coeff_le_normIntegral (g i) n).trans (Lg i)
    dsimp [g] at D
    rw [actual_coeff_repeat F P H i k n,norm_mul,norm_pow] at D
    calc
      _ ≤ (A * ‖rate (n i)‖)^k * ‖coeffLin n f‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (waveWeight_pos n).le B _) (norm_nonneg _)
      _ = A^k * (‖rate (n i)‖^k * ‖coeffLin n f‖) := by rw [mul_pow,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left D (by positivity)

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

theorem actual_classical_torus_has_all_spectral_grades (f : C(T,ℂ))
    (H : ContDiff ℝ ∞ (torusLift f)) : TorusRapid f := by
  have QQ : torusDescend (torusLift f) (actual_lift_periodic f) H.continuous=f := by
    ext z
    exact congrArg f (torusWrap_torusRepresentative z)
  intro k
  obtain ⟨C,C0,B⟩ := actual_classical_fourier_decay (torusLift f) (actual_lift_periodic f) H
    (k+2*(d+1))
  rw [QQ] at B
  apply (summable_weight_inverse (d:=d)).mul_left C |>.of_nonneg_of_le
    (torusGradeTerm_nonneg k f)
  intro n
  rw [← div_eq_mul_one_div]
  apply (le_div_iff₀ (pow_pos (waveWeight_pos n) _)).2
  rw [torusGradeTerm,mul_right_comm,← pow_add]
  exact B n

theorem actual_classical_torus_is_rapid_iff (f : C(T,ℂ)) :
    ContDiff ℝ ∞ (torusLift f) ↔ TorusRapid f :=
  ⟨actual_classical_torus_has_all_spectral_grades f,
   fun R=>(actual_torus_rapid_classically_smooth f R).1⟩

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.actual_classical_fourier_decay
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_classical_torus_has_all_spectral_grades
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_classical_torus_is_rapid_iff
