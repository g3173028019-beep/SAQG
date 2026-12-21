import Foundation.WessZuminoDuffyTransgression
import Mathlib.Analysis.Calculus.TangentCone.Pi

/-! The actual signed face currents of a finite integer 3-chain
cancel in the checked Duffy Stokes formula when the common
parameterized face homotopies are matched on their actual faces. This proves
direct homotopy invariance on this precise smooth representative
class. It does not import a global smooth-cycle or degree theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

def wzSimplexFaceSign (i : Fin 4) : ℤ := (-1)^i.val

noncomputable def wzNaturalFaceIntegral (A : SmoothSU3 WZFaceChart) (r : ℝ) : ℂ :=
  ∫ z in Icc (0 : Duffy2) 1, wzFaceCartanNatural A r z

def wzFacePrism : Set WZFaceChart := (Set.univ : Set ℝ) ×ˢ Icc (0 : Duffy2) 1

theorem wzNaturalFaceIntegral_eq_of_trace (A B : SmoothSU3 WZFaceChart)
    (h : EqOn A.field B.field wzFacePrism) (r : ℝ) :
    wzNaturalFaceIntegral A r = wzNaturalFaceIntegral B r := by
  have hu : UniqueDiffOn ℝ (Icc (0 : Duffy2) 1) := by
    rw [← pi_univ_Icc]
    exact UniqueDiffOn.univ_pi (fun i => uniqueDiffOn_Icc (show (0 : Duffy2) i < (1 : Duffy2) i
      from zero_lt_one))
  have hp : UniqueDiffOn ℝ wzFacePrism := uniqueDiffOn_univ.prod hu
  unfold wzNaturalFaceIntegral
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  have hm : (r,z) ∈ wzFacePrism := ⟨Set.mem_univ _,hz⟩
  have hA := (A.smooth.differentiable (by decide) (r,z)).hasFDerivAt.hasFDerivWithinAt
    (s := wzFacePrism)
  have hB := (B.smooth.differentiable (by decide) (r,z)).hasFDerivAt.hasFDerivWithinAt
    (s := wzFacePrism)
  have he := (hp (r,z) hm).eq (hA.congr' h.symm hm) hB
  have hc (a : WZFaceChart) : current A (r,z) a = current B (r,z) a := by
    unfold current invField dM
    rw [h hm,he]
  simp only [wzFaceCartanNatural,cartanDensity,hc]

theorem wzDuffyFaceWork_alternating_sum (U : SmoothSU3 WZBarycentricChart) (r : ℝ) :
    (∑ j : Fin 4, (wzSimplexFaceSign j : ℂ)*wzDuffyFaceWork U j r) =
      wzDuffyFaceWork U 0 r-wzDuffyFaceWork U 1 r+
        wzDuffyFaceWork U 2 r-wzDuffyFaceWork U 3 r := by
  rw [Fin.sum_univ_four]
  norm_num [wzSimplexFaceSign]
  ring

theorem wzWeightedFaces_cancel {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (d : ι → ℤ) (f : ι → κ) (A : κ → ℂ)
    (hc : ∀ k, (∑ i, if f i = k then d i else 0) = 0) :
    (∑ i, (d i : ℂ)*A (f i)) = 0 := by
  classical
  calc
    _ = ∑ i, ∑ k : κ, if f i = k then (d i : ℂ)*A k else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_ite_eq]
      simp
    _ = ∑ k : κ, ∑ i, if f i = k then (d i : ℂ)*A k else 0 := Finset.sum_comm
    _ = ∑ k : κ, ((∑ i, if f i = k then d i else 0 : ℤ) : ℂ)*A k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Int.cast_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all
    _ = 0 := by simp [hc]

noncomputable def wzDuffyChainIntegral {ι : Type*} [Fintype ι]
    (c : ι → ℤ) (U : ι → SmoothSU3 WZBarycentricChart) (r : ℝ) : ℂ :=
  ∑ i, (c i : ℂ)*boxWZ (wzDuffyCube (U i)) 0 1 r

theorem wzDuffyChain_conservation {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (c : ι → ℤ) (U : ι → SmoothSU3 WZBarycentricChart)
    (f : ι × Fin 4 → κ) (V : κ → SmoothSU3 WZFaceChart)
    (hTrace : ∀ i j, EqOn (wzDuffySimplexFace (U i) j).field (V (f (i,j))).field wzFacePrism)
    (hChain : ∀ k, (∑ a : ι × Fin 4,
      if f a = k then c a.1*wzSimplexFaceSign a.2 else 0) = 0)
    (r : ℝ) :
    HasDerivAt (wzDuffyChainIntegral c U) 0 r := by
  classical
  let A : κ → ℂ := fun k => wzNaturalFaceIntegral (V k) r
  have hA (i : ι) (j : Fin 4) : wzDuffyFaceWork (U i) j r = A (f (i,j)) := by
    exact wzNaturalFaceIntegral_eq_of_trace _ _ (hTrace i j) r
  have hcancel := wzWeightedFaces_cancel
    (fun a : ι × Fin 4 => c a.1 * wzSimplexFaceSign a.2) f A hChain
  rw [Fintype.sum_prod_type] at hcancel
  -- The chart derivative, not merely the values, factors through
  -- the actual four integrated oriented face currents.
  have h (i : ι) := (wzDuffyWZ_transgression (U i) r).const_mul (c i : ℂ)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  change HasDerivAt (wzDuffyChainIntegral c U)
    (∑ i, (c i : ℂ) * (-3 * (wzDuffyFaceWork (U i) 0 r-wzDuffyFaceWork (U i) 1 r+
      wzDuffyFaceWork (U i) 2 r-wzDuffyFaceWork (U i) 3 r))) r at hs
  suffices he :
    (∑ i, (c i : ℂ) * (-3 * (wzDuffyFaceWork (U i) 0 r-wzDuffyFaceWork (U i) 1 r+
      wzDuffyFaceWork (U i) 2 r-wzDuffyFaceWork (U i) 3 r))) = 0 by
    rwa [he] at hs
  calc
    _ = -3 * ∑ i, ∑ j : Fin 4,
        ((c i*wzSimplexFaceSign j : ℤ) : ℂ)*A (f (i,j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = (-3:ℂ)*((c i : ℂ) * ∑ j : Fin 4,
            (wzSimplexFaceSign j : ℂ)*wzDuffyFaceWork (U i) j r) := by
          rw [wzDuffyFaceWork_alternating_sum]
          ring
        _ = _ := by
          rw [Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [hA,Int.cast_mul]
          ring
    _ = 0 := by rw [hcancel,mul_zero]

theorem wzDuffyChain_integral_constant {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (c : ι → ℤ) (U : ι → SmoothSU3 WZBarycentricChart)
    (f : ι × Fin 4 → κ) (V : κ → SmoothSU3 WZFaceChart)
    (hTrace : ∀ i j, EqOn (wzDuffySimplexFace (U i) j).field (V (f (i,j))).field wzFacePrism)
    (hChain : ∀ k, (∑ a : ι × Fin 4,
      if f a = k then c a.1*wzSimplexFaceSign a.2 else 0) = 0)
    (r t : ℝ) :
    wzDuffyChainIntegral c U r = wzDuffyChainIntegral c U t :=
  is_const_of_deriv_eq_zero
    (fun s => (wzDuffyChain_conservation c U f V hTrace hChain s).differentiableAt)
    (fun s => (wzDuffyChain_conservation c U f V hTrace hChain s).deriv) r t

end SAQG.Foundation.WessZumino
