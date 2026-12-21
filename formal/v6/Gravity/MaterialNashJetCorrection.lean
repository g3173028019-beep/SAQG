import Gravity.MaterialNashNewtonChart
import Gravity.MaterialNashTorusTameDerivative

/-! Genuine finite differential operators with variable periodic
coefficients. A high coefficient grade is paid only against a low
forcing norm, as required by the explicit doubly smoothed iteration. -/
noncomputable section
open Finset UnitAddTorus
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}
local notation "ι" => Fin (d+1)
local notation "BL" => C(Torus ι,ℂ)
variable {I J M : Type*} [Fintype I] [Fintype J] [Fintype M]

def rapidCoordinate (y : RapidChannels ι J) (j : J) : SmoothTorusField d :=
  ⟨y.1 j,(actual_torus_rapid_classically_smooth (y.1 j) (y.2 j)).1⟩

def actualJetCorrectionSum
    (a : I→M→BL) (pick : I→M→J) (w : I→M→List ι)
    (y : RapidChannels ι J) : TorusChannels ι I :=
  fun i=>∑ m,a i m * (actualTorusMixed (w i m) (rapidCoordinate y (pick i m))).val

private theorem grade_coordinate {b k : ℕ} (y : RapidChannels ι J) (j : J) :
    torusGrade (b+k) (y.1 j) ≤ srGrade b k y :=
  Finset.single_le_sum (fun i _=>tsum_nonneg (torusGradeTerm_nonneg _ (y.1 i))) (Finset.mem_univ j)

private theorem grade_rapid_sum {A : Type*} (S : Finset A)
    (f : A→BL) (F : ∀ i,TorusRapid (f i)) (k : ℕ) :
    TorusRapid (∑ i ∈ S,f i) ∧ torusGrade k (∑ i ∈ S,f i)≤∑ i ∈ S,torusGrade k (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨actual_torus_rapid_zero,by simp [torusGrade,torusGradeTerm]⟩
  | insert i S H ih =>
    rw [Finset.sum_insert H,Finset.sum_insert H]
    obtain ⟨X,B⟩ := actual_torus_rapid_add_and_grade (f i) (∑ j∈S,f j) (F i) ih.1
    refine ⟨X,(B k).trans ?_⟩
    exact add_le_add (le_refl (torusGrade k (f i))) ih.2

theorem original_periodic_finite_jet_correction_tame
    (a : I→M→BL) (A : ∀ i m,TorusRapid (a i m))
    (pick : I→M→J) (w : I→M→List ι) (order : ℕ)
    (O : ∀ i m,(w i m).length≤order)
    (x : RapidChannels ι I) (y : RapidChannels ι J)
    (bₓ bᵧ L k : ℕ) (hL : bₓ+order≤bᵧ+L)
    (G₀ Gₖ : ℝ) (G₀n : 0≤G₀) (Gₖn : 0≤Gₖ)
    (low : ∀ i m,torusGrade 0 (a i m)≤G₀)
    (high : ∀ i m,torusGrade (bₓ+k) (a i m)≤Gₖ*(1+srGrade bₓ (k+L) x)) :
    let C := (Fintype.card I:ℝ)*(Fintype.card M:ℝ)*((2:ℝ)^(bₓ+k)*(2*Real.pi)^order)*(G₀+Gₖ)
    let p := actualJetCorrectionSum a pick w y
    channelsRapid p ∧ channelGrade bₓ k p ≤ C*
        (srGrade bᵧ (k+L) y+srGrade bₓ (k+L) x*srGrade bᵧ L y) := by
  intro C p
  let D (i : I) (m : M) := actualTorusMixed (w i m) (rapidCoordinate y (pick i m))
  have DR (i : I) (m : M) : TorusRapid (D i m).val :=
    actual_classical_torus_has_all_spectral_grades (D i m).val (D i m).property
  have PR (i : I) (m : M) : TorusRapid (a i m*(D i m).val) :=
    fun j=>(actual_torus_tame_product j _ _ (A i m) (DR i m)).1
  let P := (2*Real.pi)^order
  let u := srGrade bᵧ L y
  let v := srGrade bᵧ (k+L) y
  let X := srGrade bₓ (k+L) x
  have P₀ : 0≤P := by dsimp [P]; positivity [Real.pi_pos]
  have u₀ : 0≤u := sr_grade_nonneg _ _ _
  have v₀ : 0≤v := sr_grade_nonneg _ _ _
  have X₀ : 0≤X := sr_grade_nonneg _ _ _
  have uv : u≤v := sr_grade_mono bᵧ (by omega) y
  have bound (i : I) (m : M) (j b : ℕ) (H : j+order≤bᵧ+b) :
      torusGrade j (D i m).val≤P*srGrade bᵧ b y := by
    let v₀ := rapidCoordinate y (pick i m)
    have g : torusGrade (j+(w i m).length) v₀.val≤srGrade bᵧ b y :=
      (torus_grade_mono _ _ (by have := O i m; omega) v₀.val (y.2 _)).trans
        (grade_coordinate y (pick i m))
    have q : (2*Real.pi)^(w i m).length≤P :=
      pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) (O i m)
    exact (actual_torus_mixed_grade_shift v₀ (w i m) j).trans
      (mul_le_mul q g (tsum_nonneg (torusGradeTerm_nonneg _ _)) P₀)
  let B := ((2:ℝ)^(bₓ+k)*P)*(G₀+Gₖ)*(v+X*u)
  have BS (i : I) (m : M) : torusGrade (bₓ+k) (a i m*(D i m).val)≤B := by
    have R₀ := bound i m 0 L (by omega)
    have Rₖ := bound i m (bₓ+k) (k+L) (by omega)
    have A₀ := mul_le_mul (high i m) R₀ (tsum_nonneg (torusGradeTerm_nonneg _ _))
      (mul_nonneg Gₖn (by positivity : 0≤1+X))
    have A₁ := mul_le_mul (low i m) Rₖ (tsum_nonneg (torusGradeTerm_nonneg _ _)) G₀n
    refine ((actual_torus_tame_product (bₓ+k) _ _ (A i m) (DR i m)).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add A₀ A₁) (by positivity))).trans ?_
    change (2:ℝ)^(bₓ+k)*(Gₖ*(1+X)*(P*u)+G₀*(P*v)) ≤ B
    have T₀ := mul_le_mul_of_nonneg_left uv Gₖn
    have T₁ := mul_nonneg G₀n (mul_nonneg X₀ u₀)
    apply sub_nonneg.mp
    have E : B-(2:ℝ)^(bₓ+k)*(Gₖ*(1+X)*(P*u)+G₀*(P*v)) =
        ((2:ℝ)^(bₓ+k)*P)*((Gₖ*v-Gₖ*u)+G₀*(X*u)) := by dsimp only [B]; ring
    rw [E]
    exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) _) P₀)
      (add_nonneg (sub_nonneg.mpr T₀) T₁)
  have R (i : I) := grade_rapid_sum (Finset.univ : Finset M)
    (fun m=>a i m*(D i m).val) (PR i) (bₓ+k)
  refine ⟨fun i=>(R i).1,?_⟩
  change (∑ i,torusGrade (bₓ+k) (p i))≤_
  calc
    _ ≤ ∑ i : I,∑ m : M,B :=
      Finset.sum_le_sum (fun i _=>(R i).2.trans (Finset.sum_le_sum fun m _=>BS i m))
    _ = C*(v+X*u) := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; dsimp [B,C,P]; ring

#print axioms original_periodic_finite_jet_correction_tame
end SAQG.Sections.Gravity.MaterialNash
