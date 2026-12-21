import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic

/-! §9. Inversion of the actual small coordinate displacement, jointly with an
arbitrary smooth Banach parameter. There is no global bound on the derivative
in the parameter direction. Smallness is required only in the spatial direction.
The contraction argument is used again on the tangent map, so there is no
finite-dimensionality restriction on the parameter. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Function Filter
namespace SAQG.Sections.Gravity.Smooth9
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

def shift (u : P × X → X) (z : P × X) : P × X := (z.1, z.2 + u z)

def Small (u : P × X → X) : Prop :=
  ∀ p : P, ∃ K : ℝ≥0, K < 1 ∧ LipschitzWith K (fun x => u (p,x))

omit [NormedSpace ℝ P] [NormedSpace ℝ X] in
theorem shift_bijective (u : P × X → X) (hu : Small u) : Bijective (shift u) := by
  have one (p : P) (y : X) : ∃! x : X, x + u (p,x) = y := by
    obtain ⟨K,hK,hL⟩ := hu p
    have h : ContractingWith K (fun x : X => y - u (p,x)) := by
      refine ⟨hK,lipschitzWith_iff_norm_sub_le.mpr ?_⟩
      intro x z
      rw [show y - u (p,x) - (y - u (p,z)) = -(u (p,x)-u (p,z)) by abel,norm_neg]
      exact lipschitzWith_iff_norm_sub_le.mp hL x z
    refine ⟨_, (eq_sub_iff_add_eq.mp h.fixedPoint_isFixedPt.symm), ?_⟩
    exact fun x hx => h.fixedPoint_unique (eq_sub_iff_add_eq.mpr hx).symm
  constructor
  · rintro ⟨p,x⟩ ⟨q,z⟩ he
    have e : p = q := congrArg Prod.fst he
    subst q
    have e' : x + u (p,x) = z + u (p,z) := congrArg Prod.snd he
    exact Prod.ext rfl ((one p _).unique e' rfl)
  · rintro ⟨p,y⟩
    obtain ⟨x,hx,_⟩ := one p y
    exact ⟨(p,x), Prod.ext rfl hx⟩

omit [NormedSpace ℝ P] [NormedSpace ℝ X] in
def unshift (u : P × X → X) (z : P × X) : P × X := invFun (shift u) z

omit [NormedSpace ℝ P] [NormedSpace ℝ X] in
theorem unshift_shift {u : P × X → X} (hu : Small u) (z : P × X) :
    unshift u (shift u z) = z := leftInverse_invFun (shift_bijective u hu).1 z

omit [NormedSpace ℝ P] [NormedSpace ℝ X] in
theorem shift_unshift {u : P × X → X} (hu : Small u) (z : P × X) :
    shift u (unshift u z) = z := invFun_eq ((shift_bijective u hu).2 z)

omit [NormedSpace ℝ P] [NormedSpace ℝ X] in
theorem unshift_first {u : P × X → X} (hu : Small u) (z : P × X) :
    (unshift u z).1 = z.1 := by
  change (shift u (unshift u z)).1 = _
  rw [shift_unshift hu]

omit [NormedSpace ℝ P] [NormedSpace ℝ X] in
theorem inverse_displacement {u : P × X → X} (hu : Small u) (z : P × X) :
    (unshift u z).2 - z.2 = - u (unshift u z) := by
  have e : (unshift u z).2 + u (unshift u z) = z.2 := congrArg Prod.snd (shift_unshift hu z)
  exact sub_eq_iff_eq_add.mpr (by rw [← e]; abel)

omit [CompleteSpace X] in
theorem small_linearization {u : P × X → X} (hu : Small u) (z : P × X)
    (D : P × X →L[ℝ] X) (hD : HasFDerivAt u D z) : Small D := by
  obtain ⟨K,hK,hL⟩ := hu z.1
  have aux := hD.comp (f := fun x : X => (z.1,x)) z.2
    ((hasFDerivAt_const (𝕜:=ℝ) (c:=z.1) (x:=z.2)).prodMk (hasFDerivAt_id _))
  have B := aux.le_of_lipschitz hL
  intro p
  refine ⟨K,hK,lipschitzWith_iff_norm_sub_le.mpr ?_⟩
  intro x y
  rw [← map_sub,show (p,x) - (p,y) = (0,x-y) by simp]
  have f := (ContinuousLinearMap.le_of_opNorm_le _ B (x-y))
  simpa using f

variable [CompleteSpace P]
theorem unshift_smooth {u : P × X → X} (hu : Small u) (h : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (unshift u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  obtain ⟨z,rfl⟩ := (shift_bijective u hu).2 w
  have D := (h.differentiable (by simp) z).hasFDerivAt
  let L := (ContinuousLinearMap.fst ℝ P X).prod
    (ContinuousLinearMap.snd ℝ P X + fderiv ℝ u z)
  have b : Bijective L := shift_bijective _ (small_linearization hu z _ D)
  let e : (P × X) ≃L[ℝ] P × X := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr b.1) (LinearMap.range_eq_top.mpr b.2)
  have H : HasFDerivAt (shift u) (e : (P × X) →L[ℝ] P × X) z :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add D)
  have S : ContDiffAt ℝ ∞ (shift u) z :=
    (contDiff_fst.prodMk (contDiff_snd.add h)).contDiffAt
  have nz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  apply (S.to_localInverse H nz).congr_of_eventuallyEq
  exact (S.hasStrictFDerivAt H nz).localInverse_unique
    (Eventually.of_forall (unshift_shift hu))

end SAQG.Sections.Gravity.Smooth9
#print axioms SAQG.Sections.Gravity.Smooth9.shift_bijective
#print axioms SAQG.Sections.Gravity.Smooth9.unshift_smooth
