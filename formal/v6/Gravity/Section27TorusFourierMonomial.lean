import Gravity.Section27TorusPeriodicDeriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! Actual Euclidean monomials of the normalized torus: pure imaginary
linear phase, exact coordinate derivatives and uniform derivative bounds. -/
namespace SAQG.Gravity.Section27Fourier
open MeasureTheory Function Complex
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1800000

def mode (n : Wave) (x : Plane) : ℂ := UnitAddTorus.mFourier n (wrap x)

def phase (n : Wave) : Plane →L[ℝ] ℝ :=
  (2*Real.pi) • (((n 0:ℤ):ℝ) • ContinuousLinearMap.proj 0 +
    ((n 1:ℤ):ℝ) • ContinuousLinearMap.proj 1)

def cisPhase (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*I)

theorem phase_apply (n : Wave) (x : Plane) :
    phase n x = 2*Real.pi*((n 0:ℝ)*x 0+(n 1:ℝ)*x 1) := rfl

theorem mode_eq_cis (n : Wave) : mode n = cisPhase ∘ phase n := by
  funext x
  simp only [mode,wrap,UnitAddTorus.mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,
    AddCircle.fourier_coe_apply,Complex.ofReal_one,div_one,Function.comp_apply,cisPhase,phase_apply]
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem cisPhase_smooth : ContDiff ℝ ∞ cisPhase :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

theorem hasDerivAt_cisPhase (x : ℝ) :
    HasDerivAt cisPhase (I*cisPhase x) x := by
  have F : HasDerivAt (fun z : ℂ => Complex.exp (z*I)) (Complex.exp ((x:ℂ)*I)*I) (x:ℂ) := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (x:ℂ)).mul_const I).cexp
  have J := F.comp_ofReal
  change HasDerivAt (fun y : ℝ => Complex.exp ((y:ℂ)*I)) (I*Complex.exp ((x:ℂ)*I)) x
  rw [mul_comm I]
  exact J

theorem cisPhase_iteratedDeriv (k : ℕ) (x : ℝ) :
    iteratedDeriv k cisPhase x = I^k*cisPhase x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,funext ih]
    rw [((hasDerivAt_cisPhase x).const_mul (I^k)).deriv,pow_succ,mul_assoc]

theorem mode_smooth (n : Wave) : ContDiff ℝ ∞ (mode n) := by
  rw [mode_eq_cis]
  exact cisPhase_smooth.comp (phase n).contDiff

private theorem realAbsInt (n : ℤ) : |(n:ℝ)|=(n.natAbs:ℝ) := by
  rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]

theorem norm_phase_le (n : Wave) :
    ‖phase n‖≤ 2*Real.pi*((n 0).natAbs+(n 1).natAbs : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [phase_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0<2*Real.pi)]
  calc
    _ ≤ (2*Real.pi)*(|(n 0:ℝ)*x 0|+|(n 1:ℝ)*x 1|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ _ := by
      have Bound : |(n 0:ℝ)*x 0|+|(n 1:ℝ)*x 1| ≤
          ((n 0).natAbs+(n 1).natAbs : ℝ)*‖x‖ := by
        rw [abs_mul,abs_mul,realAbsInt,realAbsInt,add_mul]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x (0:Fin 2)) (Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x (1:Fin 2)) (Nat.cast_nonneg _)
      -- Associate the fixed normalization only after the norm bound.
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left Bound
        (mul_nonneg (by norm_num : (0:ℝ)≤2) Real.pi_pos.le)

theorem mode_iteratedFDeriv_bound (n : Wave) (k : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ k (mode n) x‖ ≤ ‖phase n‖^k := by
  rw [mode_eq_cis,(phase n).iteratedFDeriv_comp_right cisPhase_smooth x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Finset.prod_const,Finset.card_fin, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    cisPhase_iteratedDeriv,norm_mul,norm_pow,norm_I,cisPhase,norm_exp_ofReal_mul_I,one_pow,
    one_mul,one_mul]

theorem mode_iteratedFDeriv_bound_smul (n : Wave) (A : ℂ) (k : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ k (fun y => A • mode n y) x‖ ≤ ‖A‖*‖phase n‖^k := by
  rw [iteratedFDeriv_const_smul_apply' ((mode_smooth n).of_le (by simp : (k : ℕ∞ω)≤∞)).contDiffAt,
    norm_smul]
  exact mul_le_mul_of_nonneg_left (mode_iteratedFDeriv_bound n k x) (norm_nonneg _)

theorem phase_axis (n : Wave) (i : Fin 2) :
    phase n (Pi.single i (1:ℝ)) = 2*Real.pi*(n i:ℝ) := by
  fin_cases i <;> simp [phase_apply]

theorem mode_iteratedFDeriv_on_directions (n : Wave) (k : ℕ) (x : Plane)
    (v : Fin k → Plane) :
    iteratedFDeriv ℝ k (mode n) x v = (∏ j,phase n (v j)) • ((I^k)*mode n x) := by
  rw [mode_eq_cis,(phase n).iteratedFDeriv_comp_right cisPhase_smooth x (by simp)]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,cisPhase_iteratedDeriv]
  rfl

#print axioms mode_eq_cis
#print axioms cisPhase_iteratedDeriv
#print axioms norm_phase_le
#print axioms mode_iteratedFDeriv_bound
#print axioms mode_iteratedFDeriv_bound_smul
#print axioms mode_iteratedFDeriv_on_directions

end
end SAQG.Gravity.Section27Fourier
