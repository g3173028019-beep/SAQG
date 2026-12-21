import Causal.CutConstraintCore
import Causal.Unitary
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Complex.Trigonometric

/-! Physically normalize the gauge fibers of the constraint solutions
using a finite positive window of the displacement volume. The norm
read from every such window is exactly the canonical L²(dQ) norm.
We do not mistake the joint kernel for a subspace of flat L²(dζ dQ)
over four infinite-volume displacement directions. -/
namespace SAQG.Causal
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem cut_phase_unit_norm (ħ : ℝ) (G : ConstraintPhase) (z : TipDirections) (q : ℝ) :
    ‖constraintPhaseUnit ħ G z q‖=1 := by
  unfold constraintPhaseUnit
  rw [show Complex.I * (G z q:ℂ)/(ħ:ℂ) = ((G z q/ħ:ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem constraint_dress_squared_norm (ħ : ℝ) (G : ConstraintPhase) (ψ : ℝ→ℂ)
    (z : TipDirections) (q : ℝ) :
    ENNReal.ofReal (‖constraintDress ħ G (fun _ q => ψ q) z q‖^2) =
      ENNReal.ofReal (‖ψ q‖^2) := by
  unfold constraintDress
  rw [norm_mul,cut_phase_unit_norm,one_mul]

theorem constraint_gauge_volume_factors (ħ : ℝ) (G : ConstraintPhase) (ψ : ℝ→ℂ)
    (hψ : Measurable ψ) (μ : Measure TipDirections) [SFinite μ] :
    (∫⁻ z : TipDirections × ℝ,
      ENNReal.ofReal (‖constraintDress ħ G (fun _ q => ψ q) z.1 z.2‖^2)
      ∂μ.prod (volume : Measure ℝ)) =
      μ univ*(∫⁻ q : ℝ, ENNReal.ofReal (‖ψ q‖^2) ∂volume) := by
  simp only [constraint_dress_squared_norm]
  let P : ℝ→ℝ≥0∞ := fun q => ENNReal.ofReal (‖ψ q‖^2)
  have Q : Measurable P := by unfold P; fun_prop
  simpa only [lintegral_const,one_mul] using
    (lintegral_prod_mul (μ:=μ) (ν:=(volume : Measure ℝ))
      (f:=fun _ => (1:ℝ≥0∞)) (g:=P) measurable_const.aemeasurable Q.aemeasurable)

theorem constraint_divide_out_gauge_volume (ħ : ℝ) (G : ConstraintPhase) (ψ : ℝ→ℂ)
    (hψ : Measurable ψ) (μ : Measure TipDirections) [SFinite μ]
    (m0 : μ univ≠0) (mf : μ univ≠∞) :
    (∫⁻ z : TipDirections × ℝ,
      ENNReal.ofReal (‖constraintDress ħ G (fun _ q => ψ q) z.1 z.2‖^2)
      ∂μ.prod (volume : Measure ℝ)) / μ univ =
      ∫⁻ q : ℝ, ENNReal.ofReal (‖ψ q‖^2) ∂volume := by
  rw [constraint_gauge_volume_factors ħ G ψ hψ μ, mul_comm (μ univ), ENNReal.mul_div_cancel_right m0 mf]

/-- Physical representatives need only be differentiable in ζ. Every
reduced L² class has a representative annihilated pointwise by the
four differential constraints, without making an invalid L²(ζ) claim. -/
theorem dressed_l2_representative_annihilated {ħ : ℝ} (H : ħ≠0) {G : ConstraintPhase}
    (g : ∀ q, ContDiff ℝ 1 (fun z => G z q)) (ψ : Wave) :
    ∀ i z q, tipConstraint ħ G i (constraintDress ħ G (fun _ q => ψ q)) z q=0 := by
  have Gd : ∀ q, Differentiable ℝ (fun z => G z q) :=
    fun q => (g q).differentiable (by norm_num)
  intro i z q
  rw [four_tip_constraints_conjugate H Gd (fun q => differentiable_const (ψ q)) i]
  simp [constraintDress,displacementMomentum,displacementD]

/-- The physical map on constrained representatives, with reduced norm
and actual free-step operator inherited from the checked spectral map. -/
theorem cut_constraint_step_preserves_joint_kernel_and_norm {ħ τ : ℝ} (H : ħ≠0)
    {G : ConstraintPhase} (g : ∀ q, ContDiff ℝ 1 (fun z => G z q)) (ψ : Wave) :
    (∀ i z q, tipConstraint ħ G i (constraintDress ħ G (fun _ q => reducedUnitary ħ τ ψ q)) z q=0) ∧
    ‖reducedUnitary ħ τ ψ‖=‖ψ‖ :=
  ⟨dressed_l2_representative_annihilated H g _, (reducedUnitary ħ τ).norm_map ψ⟩

#print axioms constraint_divide_out_gauge_volume
#print axioms dressed_l2_representative_annihilated
#print axioms cut_constraint_step_preserves_joint_kernel_and_norm
end
end SAQG.Causal
