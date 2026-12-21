import Gravity.MaterialSmoothCofactorArray
/-! Coordinate evaluation of actual Fréchet products and finite sums. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
theorem material_actual_partial_sum {ι : Type*} [Fintype ι]
    {A : ι→H→ℝ} {q : H} (h : ∀ i,DifferentiableAt ℝ (A i) q) (e : H) :
    scalarPartial (fun x=>∑ i,A i x) e q=∑ i,scalarPartial (A i) e q := by
  unfold scalarPartial
  rw [(HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _=>(h j).hasFDerivAt)).fderiv]
  exact map_sum (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) e)
    (fun j=>fderiv ℝ (A j) q) Finset.univ

theorem material_actual_partial_mul {A B : H→ℝ} {q : H}
    (hA : DifferentiableAt ℝ A q) (hB : DifferentiableAt ℝ B q) (e : H) :
    scalarPartial (fun x=>A x*B x) e q=
      scalarPartial A e q*B q+A q*scalarPartial B e q := by
  unfold scalarPartial
  rw [(hA.hasFDerivAt.fun_mul hB.hasFDerivAt).fderiv]
  change A q*fderiv ℝ B q e+B q*fderiv ℝ A q e=_
  ring

theorem material_actual_partial_add {A B : H→ℝ} {q : H}
    (hA : DifferentiableAt ℝ A q) (hB : DifferentiableAt ℝ B q) (e : H) :
    scalarPartial (fun x=>A x+B x) e q=scalarPartial A e q+scalarPartial B e q := by
  unfold scalarPartial
  rw [(hA.hasFDerivAt.fun_add hB.hasFDerivAt).fderiv]
  rfl

theorem material_actual_partial_neg {A : H→ℝ} {q : H}
    (hA : DifferentiableAt ℝ A q) (e : H) :
    scalarPartial (fun x=>-A x) e q= -scalarPartial A e q := by
  unfold scalarPartial
  have E : HasFDerivAt (fun x=>-A x) (-(fderiv ℝ A q)) q := hA.hasFDerivAt.neg
  rw [E.fderiv]
  rfl

#print axioms material_actual_partial_sum
#print axioms material_actual_partial_mul
#print axioms material_actual_partial_add
#print axioms material_actual_partial_neg
end
end SAQG.Sections.Gravity.MaterialGramConnection
