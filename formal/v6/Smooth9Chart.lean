import Smooth9Metric

/-! §9. The torus cover and the native chart have different coordinate
types. Conjugate on the four physical directions only. In particular the
angular coordinate with period 2π is explicitly normalized. -/
noncomputable section
open Function Filter UnitAddTorus Finset
open scoped BigOperators Topology ContDiff NNReal
namespace SAQG.Sections.Gravity.Smooth9
open SAQG.Sections.Gravity.MaterialNash SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
local notation "I" => Fin 4
local notation "T" => Torus I
local notation "X" => Plane I

def spacetimeChart : Spacetime ≃L[ℝ] X :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2 / (2*Real.pi)]
    invFun := fun y => (y 0,y 1,y 2, y 3 * (2*Real.pi))
    map_add' := by
      intro x y
      funext i
      fin_cases i <;> first | rfl | (change (_+_)/(2*Real.pi)=_/(2*Real.pi)+_/(2*Real.pi); ring)
    map_smul' := by
      intro c x
      funext i
      fin_cases i <;> first | rfl | (change (c*_)/(2*Real.pi)=c*(_/(2*Real.pi)); ring)
    left_inv := by
      intro x
      change (x.1,x.2.1,x.2.2.1,x.2.2.2 / (2*Real.pi) * (2*Real.pi)) = x
      rw [div_mul_cancel₀ _ (by positivity [Real.pi_pos])]
    right_inv := by
      intro y
      funext i
      fin_cases i <;> first | rfl | (change y 3 * (2*Real.pi) / (2*Real.pi) = y 3;
                                      exact mul_div_cancel_right₀ _ (by positivity [Real.pi_pos])) }

def inChart (c : Spacetime ≃L[ℝ] X) (f : X → X) : Spacetime → Spacetime :=
  c.symm ∘ f ∘ c

theorem inChart_smooth (c : Spacetime ≃L[ℝ] X) {f : X → X} (s : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (inChart c f) := c.symm.contDiff.comp (s.comp c.contDiff)

theorem chart_inverse {u : P → I → C(T,ℂ)} (su : FamilySmooth (d:=3) u)
    (lo : Small (displacement (d:=3) u)) (p : P) (c : Spacetime ≃L[ℝ] X) :
    let ψ := inChart c (shiftedLift (u p))
    let Φ := inChart c (back (d:=3) u p)
    ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ Φ ∧ LeftInverse Φ ψ ∧ RightInverse Φ ψ := by
  intro ψ Φ
  have R := fun i => actual_classical_torus_has_all_spectral_grades _ (smooth_slice su p i)
  have sg : ContDiff ℝ ∞ (back (d:=3) u p) :=
    (back_smooth su lo).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨inChart_smooth c (actual_shift_lift_smooth _ R),inChart_smooth c sg,?_,?_⟩
  · intro x
    simp only [ψ, Φ, inChart, comp_apply,ContinuousLinearEquiv.apply_symm_apply,
      back_left lo,ContinuousLinearEquiv.symm_apply_apply]
  · intro x
    simp only [ψ, Φ, inChart, comp_apply,ContinuousLinearEquiv.apply_symm_apply,
      back_right lo,ContinuousLinearEquiv.symm_apply_apply]

theorem chart_axial {u : P → I → C(T,ℂ)} (lo : Small (displacement (d:=3) u))
    (p : P) (ax : ∀ i : I, i ≠ 0 → i ≠ 2 → ∀ z, (u p i z).re = 0)
    (x : X) (i : I) (it : i ≠ 0) (iz : i ≠ 2) :
    shiftedLift (u p) x i = x i ∧ back (d:=3) u p x i = x i := by
  have h (y : X) : shiftedLift (u p) y i = y i := by
    change y i + (u p i (torusWrap y)).re = _
    rw [ax i it iz,add_zero]
  exact ⟨h x,(h _).symm.trans (congrFun (back_right lo p x) i)⟩

end SAQG.Sections.Gravity.Smooth9
#print axioms SAQG.Sections.Gravity.Smooth9.spacetimeChart
#print axioms SAQG.Sections.Gravity.Smooth9.chart_inverse
#print axioms SAQG.Sections.Gravity.Smooth9.chart_axial
