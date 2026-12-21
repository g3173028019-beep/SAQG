import Gravity.Section27TorusFourierDecay
import Gravity.Section27TorusFourierMonomial

/-! The exact rectangular torus Laplace spectrum and physical source
mean, with no zero-mode inversion and no fictitious source. -/
namespace SAQG.Gravity.Section27Fourier
open MeasureTheory Complex Function Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1800000

def unitSquare : Set Plane := Set.univ.pi (fun _ => Icc (0:ℝ) 1)

def meanReal (F : Plane → ℝ) : ℝ :=
  ∫ z : Torus, descend F z ∂(Measure.pi fun _ : Fin 2=>oneHaar)

theorem meanReal_eq_unitSquare (F : Plane → ℝ) (P : LatticePeriodic F) :
    meanReal F = ∫ x in unitSquare,F x := by
  unfold meanReal
  have J := UnitAddTorus.integral_preimage (descend F) (fun _ => (0:ℝ))
  change (∫ z : Torus, descend F z ∂(Measure.pi fun _ : Fin 2=>oneHaar)) = _ at J
  simp only [zero_add] at J
  rw [J]
  have Eq : (fun x : Plane => descend F (fun i=>x i))=F := funext (descend_wrap F P)
  rw [Eq]
  have S : {x : Plane | ∀ i, x i∈Ioc (0:ℝ) 1} =
      Set.univ.pi (fun _ : Fin 2=>Ioc (0:ℝ) 1) := by ext x; simp
  rw [S]
  unfold unitSquare
  exact setIntegral_congr_set (Measure.pi_Ioc_ae_eq_pi_Icc
    (μ:=fun _ : Fin 2=>(volume : Measure ℝ)) (s:=Set.univ)
    (f:=fun _ : Fin 2 => (0:ℝ)) (g:=fun _ : Fin 2 => (1:ℝ)))

def complexify (F : Plane → ℝ) (x : Plane) : ℂ := F x

theorem complexify_periodic (F : Plane → ℝ) (P : LatticePeriodic F) :
    LatticePeriodic (complexify F) := fun k x=>congrArg Complex.ofReal (P k x)

theorem complexify_smooth (F : Plane → ℝ) (H : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (complexify F) := Complex.ofRealCLM.contDiff.comp H

theorem coeff_zero_complexify (F : Plane → ℝ) :
    UnitAddTorus.mFourierCoeff (descend (complexify F)) 0 = (meanReal F:ℂ) := by
  unfold UnitAddTorus.mFourierCoeff meanReal
  simp only [neg_zero,UnitAddTorus.mFourier_zero]
  change (∫ z : Torus, (1:ℂ) • Complex.ofReal (descend F z) ∂(Measure.pi fun _ : Fin 2=>oneHaar)) =
    Complex.ofReal (∫ z : Torus, descend F z ∂(Measure.pi fun _ : Fin 2=>oneHaar))
  simp only [one_smul]
  exact integral_complex_ofReal

def directionalPhase (n : Wave) (i : Fin 2) : ℝ := 2*Real.pi*(n i:ℝ)

def modeEnergy (L : Plane) (n : Wave) : ℝ :=
 (directionalPhase n 0/L 0)^2 + (directionalPhase n 1/L 1)^2

def lengthBudget (L : Plane) : ℝ := L 0 ^ 2 + L 1 ^ 2

theorem modeEnergy_nonneg (L : Plane) (n : Wave) : 0≤modeEnergy L n := by
  unfold modeEnergy
  positivity

private theorem directionalPhase_square_ge_one (n : Wave) (i : Fin 2) (I : n i ≠ 0) :
    1≤directionalPhase n i ^ 2 := by
  have A : (1:ℝ)≤|(n i:ℝ)| := by
    rw [real_abs_int]
    exact_mod_cast (show 1≤(n i).natAbs from Int.natAbs_pos.2 I)
  have B : (1:ℝ)≤(2*Real.pi)*|(n i:ℝ)| := by
    have C : 1<2*Real.pi := by linarith [Real.pi_gt_three]
    simpa only [one_mul,mul_one] using
      mul_le_mul C.le A (by norm_num : (0:ℝ)≤1) (by positivity : 0≤2*Real.pi)
  have D := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) B 2
  rw [one_pow,mul_pow,sq_abs] at D
  simpa only [directionalPhase,mul_pow] using D

theorem modeEnergy_budget (L : Plane) (Lpos : ∀ i,0<L i)
    (n : Wave) (N : n≠0) : 1≤modeEnergy L n*lengthBudget L := by
  obtain ⟨i,I⟩ := Function.ne_iff.mp N
  have D := directionalPhase_square_ge_one n i I
  have P (i : Fin 2) : (directionalPhase n i/L i)^2*(L i)^2=directionalPhase n i^2 := by
    field_simp [(Lpos i).ne']
  have E₀ := sq_nonneg (directionalPhase n 0/L 0)
  have E₁ := sq_nonneg (directionalPhase n 1/L 1)
  have B₀ := sq_nonneg (L 0)
  have B₁ := sq_nonneg (L 1)
  have C : (directionalPhase n i/L i)^2≤modeEnergy L n := by
    fin_cases i
    · change (directionalPhase n 0/L 0)^2 ≤ modeEnergy L n
      unfold modeEnergy
      linarith only [E₁]
    · change (directionalPhase n 1/L 1)^2 ≤ modeEnergy L n
      unfold modeEnergy
      linarith only [E₀]
  have B : L i ^ 2≤lengthBudget L := by
    fin_cases i
    · change L 0^2≤lengthBudget L
      unfold lengthBudget
      linarith only [B₁]
    · change L 1^2≤lengthBudget L
      unfold lengthBudget
      linarith only [B₀]
  exact (D.trans_eq (P i).symm).trans (mul_le_mul C B (sq_nonneg _) (modeEnergy_nonneg L n))

theorem modeEnergy_pos (L : Plane) (Lpos : ∀ i,0<L i)
    (n : Wave) (N : n≠0) : 0<modeEnergy L n := by
  have B : 0≤lengthBudget L := by unfold lengthBudget; positivity
  exact pos_of_mul_pos_left (zero_lt_one.trans_le (modeEnergy_budget L Lpos n N)) B

def sourceCoeff (F : Plane → ℂ) (n : Wave) : ℂ :=
  UnitAddTorus.mFourierCoeff (descend F) n

def poissonCoeff (F : Plane → ℂ) (L : Plane) (n : Wave) : ℂ :=
  if n=0 then 0 else -sourceCoeff F n/(modeEnergy L n:ℂ)

theorem poissonCoeff_norm_le (F : Plane → ℂ) (L : Plane) (Lpos : ∀ i,0<L i) (n : Wave) :
    ‖poissonCoeff F L n‖≤lengthBudget L*‖sourceCoeff F n‖ := by
  have B : 0≤lengthBudget L := by unfold lengthBudget; positivity
  by_cases N : n=0
  · simp only [poissonCoeff,N,ite_true,norm_zero]
    positivity
  · simp only [poissonCoeff,N,ite_false,norm_div,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (modeEnergy_pos L Lpos n N)]
    have K : 1/modeEnergy L n≤lengthBudget L :=
      (div_le_iff₀ (modeEnergy_pos L Lpos n N)).2 (by
        simpa only [mul_comm] using modeEnergy_budget L Lpos n N)
    rw [div_eq_mul_one_div,mul_comm ‖sourceCoeff F n‖]
    exact mul_le_mul_of_nonneg_right K (norm_nonneg _)

theorem poissonCoeff_summable (F : Plane → ℂ) (P : LatticePeriodic F) (H : ContDiff ℝ ∞ F)
    (L : Plane) (Lpos : ∀ i,0<L i) (k : ℕ) :
    Summable (fun n : Wave=>weight n^k*‖poissonCoeff F L n‖) := by
  have B := (actual_fourier_weighted_summable F P H k).mul_left (lengthBudget L)
  apply Summable.of_nonneg_of_le (fun n=>by positivity [weight_pos n]) _ B
  intro n
  change weight n^k*‖poissonCoeff F L n‖ ≤
    lengthBudget L*(weight n^k*‖sourceCoeff F n‖)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (poissonCoeff_norm_le F L Lpos n) (pow_nonneg (weight_pos n).le _)

theorem poissonCoeff_mode_inversion (F : Plane → ℂ) (L : Plane) (Lpos : ∀ i,0<L i)
    (Z : sourceCoeff F 0=0) (n : Wave) :
    -(modeEnergy L n:ℂ)*poissonCoeff F L n=sourceCoeff F n := by
  by_cases N : n=0
  · subst n
    simp [poissonCoeff,Z]
  · simp only [poissonCoeff,N,ite_false]
    have E : (modeEnergy L n:ℂ)≠0 := by exact_mod_cast (modeEnergy_pos L Lpos n N).ne'
    field_simp [E]

#print axioms meanReal_eq_unitSquare
#print axioms coeff_zero_complexify
#print axioms modeEnergy_budget
#print axioms poissonCoeff_summable
#print axioms poissonCoeff_mode_inversion

end
end SAQG.Gravity.Section27Fourier
