import Foundation.WessZuminoField

/-! Pointwise classical Wess--Zumino variation on an ungauged smooth
SU(3) chart. The source kinetic normalization is kept separate from
the trace convention; the three-form identity has its exact factor 3. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dM_comm {f g : E → Mat3} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : E) :
    dM (fun y => comm (f y) (g y)) x a =
      comm (dM f x a) (g x) + comm (f x) (dM g x a) := by
  unfold comm
  rw [dM_sub (f := fun y => f y * g y) (g := fun y => g y * f y)
    (hf.mul hg) (hg.mul hf), dM_mul hf hg,dM_mul hg hf]
  noncomm_ring

noncomputable def cartanDensity (U : SmoothSU3 E) (a b c : E) (x : E) : ℂ :=
  cartan (current U x a) (current U x b) (current U x c)

noncomputable def cubeDensity (U : SmoothSU3 E) (a b c : E) (x : E) : ℂ :=
  traceWedgeCube (current U x a) (current U x b) (current U x c)

theorem cartanDensity_contDiff_one (U : SmoothSU3 E) (a b c : E) :
    ContDiff ℝ 1 (cartanDensity U a b c) := by
  let A := current_contDiff_one U a
  let B := current_contDiff_one U b
  let C := current_contDiff_one U c
  exact traceCLM.contDiff.comp (A.mul ((B.mul C).sub (C.mul B)))

theorem cubeDensity_contDiff_one (U : SmoothSU3 E) (a b c : E) :
    ContDiff ℝ 1 (cubeDensity U a b c) := by
  have he : cubeDensity U a b c = fun x => 3 * cartanDensity U a b c x :=
    funext (fun x => traceWedgeCube_eq (current U x a) (current U x b) (current U x c))
  rw [he]
  exact contDiff_const.mul (cartanDensity_contDiff_one U a b c)

theorem cartanDensity_derivative (U : SmoothSU3 E) (x v a b c : E) :
    dC (cartanDensity U a b c) x v =
      cartanLeibniz (current U x) (dcurrent U x) v a b c := by
  let f : E → Mat3 := fun y => current U y a
  let g : E → Mat3 := fun y => current U y b
  let h : E → Mat3 := fun y => current U y c
  have hf : DifferentiableAt ℝ f x := (current_contDiff_one U a).differentiable (by decide) x
  have hg : DifferentiableAt ℝ g x := (current_contDiff_one U b).differentiable (by decide) x
  have hh : DifferentiableAt ℝ h x := (current_contDiff_one U c).differentiable (by decide) x
  have hcomm : DifferentiableAt ℝ (fun y => comm (g y) (h y)) x := (hg.mul hh).sub (hh.mul hg)
  change dC (fun y => Matrix.trace (f y * comm (g y) (h y))) x v =
    cartan (dM f x v) (g x) (h x) + cartan (dM g x v) (h x) (f x) +
      cartan (dM h x v) (f x) (g x)
  rw [dC_trace (f := fun y => f y * comm (g y) (h y)) (hf.mul hcomm),dM_mul hf hcomm,dM_comm hg hh,mul_add, Matrix.trace_add,Matrix.trace_add]
  change (cartan (f x) (dM g x v) (h x) + cartan (f x) (g x) (dM h x v))
        + cartan (dM f x v) (g x) (h x) = _
  rw [cartan_cycle (f x) (dM g x v) (h x), ← cartan_cycle (dM h x v) (f x) (g x)]
  ring

theorem cartan_exact_derivative (U : SmoothSU3 E) (x v a b c : E) :
    dC (cartanDensity U a b c) x v =
      dC (cartanDensity U v b c) x a + dC (cartanDensity U v c a) x b +
        dC (cartanDensity U v a b) x c := by
  simp_rw [cartanDensity_derivative]
  exact cartanLeibniz_is_boundary (current U x) (dcurrent U x) (maurerCartan U x) v a b c

theorem cubeDensity_derivative (U : SmoothSU3 E) (x v a b c : E) :
    dC (cubeDensity U a b c) x v = 3 * dC (cartanDensity U a b c) x v := by
  have he : cubeDensity U a b c = fun x => 3 * cartanDensity U a b c x :=
    funext (fun x => traceWedgeCube_eq (current U x a) (current U x b) (current U x c))
  rw [he]
  unfold dC
  have hF := (cartanDensity_contDiff_one U a b c).differentiable (by decide) x
  rw [(hF.hasFDerivAt.const_mul (3 : ℂ)).fderiv]
  rfl

/-- In commuting coordinate directions, with v the variation
direction and a,b,c the extension directions, this is
δ tr(j∧j∧j) = 3 d tr(η j∧j), η = U⁻¹ δU. The cyclic order
b,c; c,a; a,b incorporates the boundary signs. -/
theorem wessZumino_pointwise_exact (U : SmoothSU3 E) (x v a b c : E) :
    dC (cubeDensity U a b c) x v =
      3 * (dC (cartanDensity U v b c) x a + dC (cartanDensity U v c a) x b +
        dC (cartanDensity U v a b) x c) := by
  rw [cubeDensity_derivative,cartan_exact_derivative]

end SAQG.Foundation.WessZumino
