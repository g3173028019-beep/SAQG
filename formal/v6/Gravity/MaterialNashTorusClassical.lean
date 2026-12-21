import Gravity.MaterialNashTorusSmoothing
import Gravity.Section27TorusFourierMonomial

/-! The all-degree spectral grading yields true classical smoothness
and controls every spatial Fréchet derivative of the actual lift, for
arbitrary finite-dimensional auxiliary tori. No loss of derivatives
is hidden by restricting a priori to a single Banach order. -/
noncomputable section
open MeasureTheory UnitAddTorus Complex Function Finset
open scoped BigOperators Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Plane (ι : Type*) := ι→ℝ

def torusWrap (x : Plane ι) : Torus ι := fun j => (x j : UnitAddCircle)

def torusLift (f : C(Torus ι,ℂ)) (x : Plane ι) : ℂ := f (torusWrap x)

def nashPhase (n : Wave ι) : Plane ι →L[ℝ] ℝ :=
  (2*Real.pi) • ∑ j : ι, (n j:ℝ) • ContinuousLinearMap.proj j

theorem nashPhase_apply (n : Wave ι) (x : Plane ι) :
    nashPhase n x=2*Real.pi*∑ j, (n j:ℝ)*x j := by
  simp [nashPhase,smul_eq_mul]

theorem torusLift_mode_eq_phase (n : Wave ι) :
    torusLift (mFourier n) = SAQG.Gravity.Section27Fourier.cisPhase ∘ nashPhase n := by
  funext x
  simp only [torusLift,torusWrap,UnitAddTorus.mFourier,ContinuousMap.coe_mk,
    AddCircle.fourier_coe_apply,Complex.ofReal_one,div_one,Function.comp_apply,
    SAQG.Gravity.Section27Fourier.cisPhase,nashPhase_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem torusLift_mode_smooth (n : Wave ι) : ContDiff ℝ ∞ (torusLift (mFourier n)) := by
  rw [torusLift_mode_eq_phase]
  exact SAQG.Gravity.Section27Fourier.cisPhase_smooth.comp (nashPhase n).contDiff

private theorem nashPhase_weight (n : Wave ι) : ‖nashPhase n‖≤(2*Real.pi)*waveWeight n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [waveWeight_pos n])
  intro x
  rw [nashPhase_apply,norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ)≤2*Real.pi)]
  nth_rw 2 [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    ‖∑ j, (n j:ℝ)*x j‖ ≤ ∑ j, ‖(n j:ℝ)*x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ((n j).natAbs:ℝ)*‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,Real.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by positivity)
    _ ≤ waveWeight n * ‖x‖ := by
      rw [← Finset.sum_mul]
      rw [show ∑ j : ι, ((n j).natAbs:ℝ)=(waveOrder n:ℝ) by simp [waveOrder]]
      exact mul_le_mul_of_nonneg_right (by unfold waveWeight; linarith) (norm_nonneg _)

theorem nash_mode_iterated_norm (n : Wave ι) (k : ℕ) (x : Plane ι) :
    ‖iteratedFDeriv ℝ k (torusLift (mFourier n)) x‖ ≤ ((2*Real.pi)*waveWeight n)^k := by
  rw [torusLift_mode_eq_phase,(nashPhase n).iteratedFDeriv_comp_right
    SAQG.Gravity.Section27Fourier.cisPhase_smooth x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_fin,norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    SAQG.Gravity.Section27Fourier.cisPhase_iteratedDeriv, norm_mul,norm_pow,norm_I,
    SAQG.Gravity.Section27Fourier.cisPhase,norm_exp_ofReal_mul_I,one_pow,one_mul,one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (nashPhase_weight n) _

private theorem nash_mode_term_iterated_norm (f : C(Torus ι,ℂ)) (n : Wave ι)
    (k : ℕ) (x : Plane ι) :
    ‖iteratedFDeriv ℝ k (fun y=>coeffLin n f • torusLift (mFourier n) y) x‖ ≤
      (2*Real.pi)^k * torusGradeTerm k f n := by
  rw [iteratedFDeriv_const_smul_apply' ((torusLift_mode_smooth n).of_le (by simp : (k : ℕ∞ω)≤∞)).contDiffAt,
    norm_smul]
  apply (mul_le_mul_of_nonneg_left (nash_mode_iterated_norm n k x) (norm_nonneg _)).trans_eq
  rw [mul_pow,torusGradeTerm]
  ring

theorem actual_torus_rapid_classically_smooth (f : C(Torus ι,ℂ)) (R : TorusRapid f) :
    ContDiff ℝ ∞ (torusLift f) ∧
    ∀ (k : ℕ) (x : Plane ι), ‖iteratedFDeriv ℝ k (torusLift f) x‖ ≤
      (2*Real.pi)^k * torusGrade k f := by
  have A : Summable (fun n : Wave ι=>coeffLin n f) := by
    apply Summable.of_norm
    have K (n : Wave ι) : torusGradeTerm 0 f n=‖coeffLin n f‖ := by simp [torusGradeTerm]
    have H := R 0
    change Summable (fun n : Wave ι=>torusGradeTerm 0 f n) at H
    simpa only [K] using H
  have E : torusLift f = fun x=>∑' n : Wave ι,coeffLin n f • torusLift (mFourier n) x := by
    funext x
    exact (UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f:=f) A (torusWrap x)).tsum_eq.symm
  let v := fun k n => (2*Real.pi)^k * torusGradeTerm k f n
  have S (k : ℕ) : Summable (v k) := (R k).mul_left _
  have F (n : Wave ι) : ContDiff ℝ ∞ (fun y=>coeffLin n f • torusLift (mFourier n) y) :=
    (torusLift_mode_smooth n).const_smul _
  refine ⟨?_,fun k x=>?_⟩
  · rw [E]
    exact contDiff_tsum F (fun k _ => S k) (fun k n x _=>nash_mode_term_iterated_norm f n k x)
  · rw [E,iteratedFDeriv_tsum_apply (N:=⊤) F (fun k _=>S k)
      (fun j n y _=>nash_mode_term_iterated_norm f n j y) (by simp)]
    have N := Summable.of_nonneg_of_le
      (fun n : Wave ι=>norm_nonneg (iteratedFDeriv ℝ k (fun y=>coeffLin n f • torusLift (mFourier n) y) x))
      (fun n=>nash_mode_term_iterated_norm f n k x) (S k)
    refine (norm_tsum_le_tsum_norm N).trans ?_
    unfold torusGrade
    rw [← tsum_mul_left]
    exact N.tsum_le_tsum (fun n=>nash_mode_term_iterated_norm f n k x) (S k)

/-- The cutoff is an actual smooth function and its difference from a
rapid torus profile goes to zero uniformly in every spatial derivative
with arbitrary polynomial decay given sufficiently high grade. -/
theorem actual_torus_smoothing_classical_error (a b N : ℕ)
    (f : C(Torus ι,ℂ)) (R : TorusRapid f) (x : Plane ι) :
    ContDiff ℝ ∞ (torusLift (torusSmoothCutoff N f)) ∧
    ‖iteratedFDeriv ℝ a (torusLift (f-torusSmoothCutoff N f)) x‖ ≤
      (2*Real.pi)^a * (torusGrade (a+b) f/(1+(N:ℝ))^b) := by
  exact ⟨(actual_torus_rapid_classically_smooth _ (torus_cutoff_preserves_rapid N f R)).1,
    ((actual_torus_rapid_classically_smooth _ (torus_tail_preserves_rapid N f R)).2 a x).trans <|
      mul_le_mul_of_nonneg_left (actual_torus_smoothing_error a b N f R) (by positivity)⟩

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.nash_mode_iterated_norm
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_rapid_classically_smooth
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_smoothing_classical_error
