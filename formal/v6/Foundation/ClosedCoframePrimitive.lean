import Foundation.NullEmbeddingChart
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Actual open-chart rectangular primitive of a C¹ closed one-form:
double FTC and Fubini compare the two literal oriented paths, followed
by genuine partial-to-Fréchet regularity. No Poincaré lemma is postulated. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
open Filter Set MeasureTheory
open scoped Topology
namespace SAQG.Foundation.WessZumino
noncomputable section

def rectanglePrimitive (P Q : ℝ×ℝ→ℝ) (p : ℝ×ℝ) : ℝ :=
  (∫ x in 0..p.1,P (x,0)) + ∫ y in 0..p.2,Q (p.1,y)

private theorem rect_u_derivative (P : ℝ×ℝ→ℝ) (hP : ContDiff ℝ 1 P)
    (x y : ℝ) : HasDerivAt (fun s=>P (s,y)) (dR P (x,y) nullU) x := by
  have f : HasDerivAt (fun s : ℝ=>(s,y)) nullU x := by
    simpa [nullU] using (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (hP.differentiable (by decide) (x,y)).hasFDerivAt.comp_hasDerivAt x f

private theorem rect_v_derivative (P : ℝ×ℝ→ℝ) (hP : ContDiff ℝ 1 P)
    (x y : ℝ) : HasDerivAt (fun s=>P (x,s)) (dR P (x,y) nullV) y := by
  have f : HasDerivAt (fun s : ℝ=>(x,s)) nullV y := by
    simpa [nullV] using (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (hP.differentiable (by decide) (x,y)).hasFDerivAt.comp_hasDerivAt y f

private theorem rect_jet_cont (P : ℝ×ℝ→ℝ) (hP : ContDiff ℝ 1 P) (a : ℝ×ℝ) :
    Continuous (fun x=>dR P x a) :=
  (ContinuousLinearMap.apply ℝ ℝ a).continuous.comp (hP.continuous_fderiv (by decide))

theorem rectanglePrimitive_swap (P Q : ℝ×ℝ→ℝ) (hP : ContDiff ℝ 1 P)
    (hQ : ContDiff ℝ 1 Q) (h : ∀ p,dR P p nullV=dR Q p nullU) (x y : ℝ) :
    rectanglePrimitive P Q (x,y)=(∫ t in 0..y,Q (0,t))+(∫ s in 0..x,P (s,y)) := by
  let D := fun p=>dR P p nullV
  have DC : Continuous D := rect_jet_cont P hP nullV
  have I : IntegrableOn D (uIoc 0 x ×ˢ uIoc 0 y) :=
    (DC.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have E (s : ℝ) : ∫ t in 0..y,D (s,t)=P (s,y)-P (s,0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>rect_v_derivative P hP s t)
      ((DC.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have F (t : ℝ) : ∫ s in 0..x,D (s,t)=Q (x,t)-Q (0,t) := by
    have line (s : ℝ) : HasDerivAt (fun u=>Q (u,t)) (D (s,t)) s := by
      change HasDerivAt (fun u=>Q (u,t)) (dR P (s,t) nullV) s
      rw [h]
      exact rect_u_derivative Q hQ s t
    have J : IntervalIntegrable (fun s=>D (s,t)) volume 0 x :=
      (DC.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>line s) J
  have W := intervalIntegral_intervalIntegral_swap (F:=fun s t=>D (s,t))
    (a:=0) (b:=x) (c:=0) (d:=y) I
  simp_rw [E,F] at W
  have IP (t : ℝ) : IntervalIntegrable (fun s=>P (s,t)) volume 0 x :=
    (hP.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have IQ (s : ℝ) : IntervalIntegrable (fun t=>Q (s,t)) volume 0 y :=
    (hQ.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (IP y) (IP 0),
    intervalIntegral.integral_sub (IQ x) (IQ 0)] at W
  unfold rectanglePrimitive
  linarith

def rectPrimitiveJet (P Q : ℝ×ℝ→ℝ) (p : ℝ×ℝ) : (ℝ×ℝ)→L[ℝ]ℝ :=
  ((1:ℝ→L[ℝ]ℝ).smulRight (P p)).coprod ((1:ℝ→L[ℝ]ℝ).smulRight (Q p))

theorem actual_rectangle_primitive_derivative (P Q : ℝ×ℝ→ℝ) (hP : ContDiff ℝ 1 P)
    (hQ : ContDiff ℝ 1 Q) (h : ∀ p,dR P p nullV=dR Q p nullU) (p : ℝ×ℝ) :
    HasFDerivAt (rectanglePrimitive P Q) (rectPrimitiveJet P Q p) p := by
  let f := fun x y : ℝ=>rectanglePrimitive P Q (x,y)
  let A := fun x y : ℝ=>(1:ℝ→L[ℝ]ℝ).smulRight (P (x,y))
  let B := fun x y : ℝ=>(1:ℝ→L[ℝ]ℝ).smulRight (Q (x,y))
  have dX (x y : ℝ) : HasDerivAt (fun x=>f x y) (P (x,y)) x := by
    have Eq : (fun x=>f x y)=(fun x=>(∫ t in 0..y,Q (0,t))+(∫ s in 0..x,P (s,y))) :=
      funext (fun x=>rectanglePrimitive_swap P Q hP hQ h x y)
    have C : Continuous (fun x=>P (x,y)) := hP.continuous.comp (continuous_id.prodMk continuous_const)
    rw [Eq]
    exact (intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 x)
      C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).const_add _
  have dY (x y : ℝ) : HasDerivAt (f x) (Q (x,y)) y := by
    unfold f rectanglePrimitive
    dsimp only
    have C : Continuous (fun y=>Q (x,y)) := hQ.continuous.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 y)
      C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).const_add _
  have hX : ∀ᶠ v in 𝓝 p,HasFDerivAt (f · v.2) (A v.1 v.2) v.1 :=
    Eventually.of_forall (fun v=>(dX v.1 v.2).hasFDerivAt)
  have hY : ∀ᶠ v in 𝓝 p,HasFDerivAt (f v.1 ·) (B v.1 v.2) v.2 :=
    Eventually.of_forall (fun v=>(dY v.1 v.2).hasFDerivAt)
  let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1:ℝ→L[ℝ]ℝ)
  have cA : Continuous (Function.uncurry A) := L.continuous.comp hP.continuous
  have cB : Continuous (Function.uncurry B) := L.continuous.comp hQ.continuous
  exact (hasStrictFDerivAt_uncurry_coprod (f:=f) (f₁:=A) (f₂:=B) (u:=p)
    hX hY cA.continuousAt cB.continuousAt).hasFDerivAt

theorem actual_rectangle_primitive_smooth (P Q : ℝ×ℝ→ℝ) (hP : ContDiff ℝ 1 P)
    (hQ : ContDiff ℝ 1 Q) (h : ∀ p,dR P p nullV=dR Q p nullU) :
    ContDiff ℝ 2 (rectanglePrimitive P Q) := by
  let D := actual_rectangle_primitive_derivative P Q hP hQ h
  rw [show (2:WithTop ℕ∞)=1+1 by decide,contDiff_succ_iff_fderiv_apply]
  refine ⟨fun p=>(D p).differentiableAt,by norm_num,?_⟩
  intro v
  have X : (fun p : ℝ×ℝ=>fderiv ℝ (rectanglePrimitive P Q) p v) =
      fun p=>P p*v.1+Q p*v.2 := by
    funext z
    rw [(D z).fderiv]
    unfold rectPrimitiveJet
    simp [ContinuousLinearMap.coprod_apply,ContinuousLinearMap.smulRight_apply,mul_comm]
  rw [X]
  exact (hP.mul contDiff_const).add (hQ.mul contDiff_const)

theorem actual_rectangle_primitive_readback (P Q : ℝ×ℝ→ℝ) (hP : ContDiff ℝ 1 P)
    (hQ : ContDiff ℝ 1 Q) (h : ∀ p,dR P p nullV=dR Q p nullU) (p v : ℝ×ℝ) :
    dR (rectanglePrimitive P Q) p v=P p*v.1+Q p*v.2 := by
  unfold dR
  rw [(actual_rectangle_primitive_derivative P Q hP hQ h p).fderiv]
  simp [rectPrimitiveJet,ContinuousLinearMap.coprod_apply,ContinuousLinearMap.smulRight_apply,mul_comm]

#print axioms rectanglePrimitive_swap
#print axioms actual_rectangle_primitive_smooth
#print axioms actual_rectangle_primitive_readback
end
end SAQG.Foundation.WessZumino
