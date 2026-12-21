import Foundation.WessZuminoDuffyMeasure
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Signed change of variables on an actual inverse sheet and finite
disjoint signed sheets. Compact support/normalization is provided by
a genuine smooth bump. This is not a proof that a given SU(2) cycle
has been reduced to these sheets. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

theorem wzNormalizedBump_in_open (B : Set Real3) (hB : IsOpen B)
    (y : Real3) (hy : y ∈ B) :
    ∃ g : Real3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      Function.support g ⊆ B ∧ (∫ y in B,g y) = 1 := by
  obtain ⟨r,hr,hrB⟩ := Metric.isOpen_iff.mp hB y hy
  let b : ContDiffBump y := ⟨r/2,r,by positivity,by linarith⟩
  have ht : Function.support (b.normed (volume : Measure Real3)) ⊆ B := by
    rw [b.support_normed_eq]
    exact hrB
  exact ⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,ht,
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by
        by_contra h
        exact hx (ht h))).trans b.integral_normed⟩

theorem wzSignedSheet_changeVariables (f : Real3 → Real3) (L : Real3 → Real3 →L[ℝ] Real3)
    (S B : Set Real3) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasFDerivWithinAt f (L x) S x) (hinj : InjOn f S) (him : f '' S = B)
    (ε : ℤ) (hsign : ∀ x ∈ S, (L x).det = (ε : ℝ)*|(L x).det|) (g : Real3 → ℝ) :
    (∫ x in S,(L x).det * g (f x)) = (ε : ℝ) * ∫ y in B,g y := by
  have hc := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure Real3)) hS hf hinj g
  rw [him] at hc
  calc
    _ = ∫ x in S,(ε : ℝ) * (|(L x).det| * g (f x)) := by
      apply setIntegral_congr_fun hS
      intro x hx
      change (L x).det * g (f x) = (ε : ℝ) * (|(L x).det| * g (f x))
      calc
        _ = ((ε : ℝ) * |(L x).det|) * g (f x) :=
          congrArg (fun d : ℝ => d * g (f x)) (hsign x hx)
        _ = _ := mul_assoc _ _ _
    _ = (ε : ℝ) * ∫ x in S, |(L x).det| * g (f x) := integral_const_mul _ _
    _ = _ := by
      simpa only [smul_eq_mul] using congrArg (fun z : ℝ => (ε : ℝ)*z) hc.symm

theorem wzFiniteSignedSheets_integral {ι : Type*} [Fintype ι]
    (f : Real3 → Real3) (L : Real3 → Real3 →L[ℝ] Real3) (g : Real3 → ℝ)
    (S : ι → Set Real3) (B : Set Real3) (hm : ∀ a, MeasurableSet (S a))
    (hd : Pairwise (fun a b => Disjoint (S a) (S b)))
    (hf : ∀ a x, x ∈ S a → HasFDerivWithinAt f (L x) (S a) x)
    (hi : ∀ a, InjOn f (S a)) (him : ∀ a, f '' S a = B)
    (ε : ι → ℤ) (hsign : ∀ a x, x ∈ S a → (L x).det = (ε a : ℝ)*|(L x).det|)
    (hint : ∀ a, IntegrableOn (fun x => (L x).det * g (f x)) (S a))
    (hOne : (∫ y in B,g y) = 1) :
    (∫ x in ⋃ a, S a,(L x).det * g (f x)) = ((∑ a, ε a : ℤ) : ℝ) := by
  rw [integral_iUnion_fintype hm hd hint]
  have hh (a : ι) := wzSignedSheet_changeVariables f L (S a) B (hm a)
    (hf a) (hi a) (him a) (ε a) (hsign a) g
  simp only [hh,hOne,mul_one,Int.cast_sum]

end SAQG.Foundation.WessZumino
