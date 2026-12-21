import Gravity.Section27TorusTimeDecay
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod

/-! A single canonical time-dependent spatial inverse, with joint
classical smoothness for compact-time jointly smooth periodic data.
The estimates precede the selection of any individual time. -/
namespace SAQG.Gravity.Section27Fourier
open MeasureTheory Set Function Complex Filter
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2400000

def timedPoissonCoeff (F : SpaceTime→ℂ) (L : Plane) (n : Wave) (t : ℝ) : ℂ :=
  poissonCoeff (fun x=>F (t,x)) L n

theorem hasTimeDerivAt_timedPoissonCoeff (F : SpaceTime→ℂ) (H : ContDiff ℝ ∞ F)
    (P : SpatiallyPeriodic F) (L : Plane) (n : Wave) (t : ℝ) :
    HasDerivAt (timedPoissonCoeff F L n) (timedPoissonCoeff (timePartial F) L n t) t := by
  by_cases Z : n=0
  · simp only [timedPoissonCoeff,poissonCoeff,Z,ite_true]
    exact hasDerivAt_const t (0:ℂ)
  · have E (J : SpaceTime→ℂ) :
        timedPoissonCoeff J L n = fun u=>-(modeEnergy L n:ℂ)⁻¹*timedCoeff J n u := by
      funext u
      simp only [timedPoissonCoeff,poissonCoeff,Z,ite_false,div_eq_mul_inv,timedCoeff]
      ring
    rw [E F,E (timePartial F)]
    exact (hasTimeDerivAt_timedCoeff F H P n t).const_mul (-(modeEnergy L n:ℂ)⁻¹)

theorem timedPoissonCoeff_timePower (F : SpaceTime→ℂ) (H : ContDiff ℝ ∞ F)
    (P : SpatiallyPeriodic F) (L : Plane) (n : Wave) (k : ℕ) :
    iteratedDeriv k (timedPoissonCoeff F L n) = timedPoissonCoeff (timePower k F) L n := by
  induction k with
  | zero => simp [timePower]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    obtain ⟨H',P'⟩ := timePower_smooth_periodic F H P k
    funext t
    unfold timePower
    rw [Function.iterate_succ_apply']
    exact (hasTimeDerivAt_timedPoissonCoeff (timePower k F) H' P' L n t).deriv

theorem timedPoissonCoeff_smooth (F : SpaceTime→ℂ) (H : ContDiff ℝ ∞ F)
    (P : SpatiallyPeriodic F) (L : Plane) (n : Wave) :
    ContDiff ℝ ∞ (timedPoissonCoeff F L n) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  rw [timedPoissonCoeff_timePower F H P L n]
  obtain ⟨H',P'⟩ := timePower_smooth_periodic F H P j
  exact fun t=>(hasTimeDerivAt_timedPoissonCoeff _ H' P' L n t).differentiableAt

theorem timedPoissonCoeff_uniform_rapid (F : SpaceTime→ℂ) (H : ContDiff ℝ ∞ F)
    (P : SpatiallyPeriodic F) {R : ℝ} (S : TimeSlab R F)
    (L : Plane) (Lpos : ∀ i,0<L i) (j k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (t : ℝ) (n : Wave),
      weight n^k * ‖iteratedDeriv j (timedPoissonCoeff F L n) t‖≤C := by
  obtain ⟨C,C0,B⟩ := timedCoeff_uniform_rapid F H P S j k
  have L0 : 0≤lengthBudget L := by unfold lengthBudget; positivity
  refine ⟨lengthBudget L*C,mul_nonneg L0 C0,?_⟩
  intro t n
  rw [timedPoissonCoeff_timePower F H P L n]
  let g := fun x=>timePower j F (t,x)
  have R₁ := poissonCoeff_norm_le g L Lpos n
  have R₂ := B t n
  rw [timedCoeff_timePower F H P] at R₂
  change weight n^k*‖sourceCoeff g n‖≤C at R₂
  change weight n^k*‖poissonCoeff g L n‖≤ _
  calc
    _ ≤ weight n^k*(lengthBudget L * ‖sourceCoeff g n‖) :=
      mul_le_mul_of_nonneg_left R₁ (pow_nonneg (weight_pos n).le _)
    _ = lengthBudget L*(weight n^k*‖sourceCoeff g n‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left R₂ L0

private theorem comp_fst_iteratedNorm (f : ℝ→ℂ) (H : ContDiff ℝ ∞ f) (k : ℕ) (p : SpaceTime) :
    ‖iteratedFDeriv ℝ k (fun q : SpaceTime=>f q.1) p‖ ≤ ‖iteratedDeriv k f p.1‖ := by
  let A := ContinuousLinearMap.fst ℝ ℝ Plane
  change ‖iteratedFDeriv ℝ k (f ∘ A) p‖≤_
  rw [A.iteratedFDeriv_comp_right H p (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_fin,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have V : ‖A‖^k≤1 := by
    have Fst : ‖A‖≤1 := ContinuousLinearMap.norm_fst_le ℝ ℝ Plane
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg A) Fst k
  change ‖iteratedDeriv k f p.1‖ * ‖A‖^k≤‖iteratedDeriv k f p.1‖
  simpa only [mul_one] using mul_le_mul_of_nonneg_left V (norm_nonneg (iteratedDeriv k f p.1))

private theorem comp_snd_mode_iteratedNorm (n : Wave) (k : ℕ) (p : SpaceTime) :
    ‖iteratedFDeriv ℝ k (fun q : SpaceTime=>mode n q.2) p‖ ≤ ((4*Real.pi)*weight n)^k := by
  let A := ContinuousLinearMap.snd ℝ ℝ Plane
  change ‖iteratedFDeriv ℝ k (mode n ∘ A) p‖≤_
  rw [A.iteratedFDeriv_comp_right (mode_smooth n) p (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_fin]
  have V : ‖A‖^k≤1 := by
    have Snd : ‖A‖≤1 := ContinuousLinearMap.norm_snd_le ℝ ℝ Plane
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg A) Snd k
  calc
    _ ≤ ‖iteratedFDeriv ℝ k (mode n) (A p)‖*1 :=
      mul_le_mul_of_nonneg_left V (norm_nonneg _)
    _ ≤ ‖phase n‖^k := by rw [mul_one]; exact mode_iteratedFDeriv_bound n k (A p)
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (phase_weight_bound n) k

def timedMode (F : SpaceTime→ℂ) (L : Plane) (n : Wave) (p : SpaceTime) : ℂ :=
  timedPoissonCoeff F L n p.1 • mode n p.2

theorem timedMode_smooth (F : SpaceTime→ℂ) (H : ContDiff ℝ ∞ F)
    (P : SpatiallyPeriodic F) (L : Plane) (n : Wave) : ContDiff ℝ ∞ (timedMode F L n) :=
  ((timedPoissonCoeff_smooth F H P L n).comp contDiff_fst).smul
    ((mode_smooth n).comp contDiff_snd)

/-- An absolutely summable majorant for *each full space-time*
Fréchet derivative. It is obtained from the real bilinear Leibniz
bound, the actual time coefficient decay, and the exact spatial
mode estimates. -/
theorem timedMode_joint_majorant (F : SpaceTime→ℂ) (H : ContDiff ℝ ∞ F)
    (P : SpatiallyPeriodic F) {R : ℝ} (S : TimeSlab R F)
    (L : Plane) (Lpos : ∀ i,0<L i) (k : ℕ) :
    ∃ v : Wave→ℝ, Summable v ∧ ∀ n p, ‖iteratedFDeriv ℝ k (timedMode F L n) p‖≤v n := by
  choose C C0 B using fun j : ℕ=>timedPoissonCoeff_uniform_rapid F H P S L Lpos j (k+4)
  let c := (4*Real.pi)^k
  let D := ∑ j∈Finset.range (k+1), (k.choose j:ℝ)*(C j*c)
  refine ⟨fun n=>D*(1/weight n^4),summable_weight_reciprocal.mul_left D,?_⟩
  intro n p
  let W := weight n
  have W0 : 0<W := weight_pos n
  have W1 : 1≤W := weight_one_le n
  have P₁ : (1:ℝ)≤4*Real.pi := by linarith [Real.pi_gt_three]
  have V := norm_iteratedFDeriv_smul_le ((timedPoissonCoeff_smooth F H P L n).comp contDiff_fst)
    ((mode_smooth n).comp contDiff_snd) p (show (k:ℕ∞ω)≤∞ by simp)
  apply V.trans
  have BT (j : ℕ) :
      ‖iteratedFDeriv ℝ j (fun q : SpaceTime=>timedPoissonCoeff F L n q.1) p‖ ≤ C j/W^(k+4) := by
    apply (comp_fst_iteratedNorm _ (timedPoissonCoeff_smooth F H P L n) j p).trans
    apply (le_div_iff₀ (pow_pos W0 _)).2
    simpa only [mul_comm] using B j p.1 n
  have BS (j : ℕ) :
      ‖iteratedFDeriv ℝ (k-j) (fun q : SpaceTime=>mode n q.2) p‖≤c*W^k := by
    apply (comp_snd_mode_iteratedNorm n (k-j) p).trans
    unfold c W
    have E : 1≤(4*Real.pi)*weight n := by
      have J := mul_le_mul P₁ (weight_one_le n) (by norm_num : (0:ℝ)≤1) (by positivity)
      simpa only [one_mul] using J
    calc
      _ ≤ ((4*Real.pi)*weight n)^k := pow_le_pow_right₀ E (Nat.sub_le k j)
      _ = _ := mul_pow _ _ _
  calc
    _ ≤ ∑ j∈Finset.range (k+1), (k.choose j:ℝ)*(C j/W^(k+4))*(c*W^k) := by
      apply Finset.sum_le_sum
      intro j _
      have J := mul_le_mul_of_nonneg_left (BT j) (Nat.cast_nonneg (k.choose j))
      exact mul_le_mul J (BS j) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity [C0 j,W0]))
    _ = D*(1/W^4) := by
      unfold D
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      field_simp [W0.ne']
    _ = _ := rfl

def timedComplexSolution (F : SpaceTime→ℂ) (L : Plane) (p : SpaceTime) : ℂ :=
  ∑' n, timedMode F L n p

theorem timedComplexSolution_joint_smooth (F : SpaceTime→ℂ) (H : ContDiff ℝ ∞ F)
    (P : SpatiallyPeriodic F) {R : ℝ} (S : TimeSlab R F)
    (L : Plane) (Lpos : ∀ i,0<L i) : ContDiff ℝ ∞ (timedComplexSolution F L) := by
  choose v VS B using timedMode_joint_majorant F H P S L Lpos
  exact contDiff_tsum (v:=v) (fun n=>timedMode_smooth F H P L n)
    (fun k _=>VS k) (fun k n p _=>B k n p)

theorem timedComplexSolution_actual_spatial_equation (F : SpaceTime→ℂ)
    (H : ContDiff ℝ ∞ F) (P : SpatiallyPeriodic F)
    (L : Plane) (Lpos : ∀ i,0<L i) (t : ℝ) (Z : timedCoeff F 0 t=0) :
    LatticePeriodic (fun x=>timedComplexSolution F L (t,x)) ∧
    ContDiff ℝ ∞ (fun x=>timedComplexSolution F L (t,x)) ∧
    ∀ x, rectangularLap L (fun y=>timedComplexSolution F L (t,y)) x=F (t,x) := by
  exact actual_complex_poisson_solution (fun x=>F (t,x)) (P t)
    (H.comp (contDiff_const.prodMk contDiff_id)) L Lpos Z

#print axioms timedPoissonCoeff_timePower
#print axioms timedPoissonCoeff_uniform_rapid
#print axioms timedMode_joint_majorant
#print axioms timedComplexSolution_joint_smooth
#print axioms timedComplexSolution_actual_spatial_equation

end
end SAQG.Gravity.Section27Fourier
