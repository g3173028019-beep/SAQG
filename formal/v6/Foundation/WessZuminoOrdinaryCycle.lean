import Foundation.WessZuminoFiniteCycleDeformation
import Foundation.WessZuminoDuffyIntegral

/-! The avoided-pole reduction for a genuine finite smooth 3-cycle,
with its ordinary oriented affine simplex Cartan integrals. This
contains no assertion that an SU(2) cycle has an integer period. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

noncomputable def wzOrdinaryChainIntegral {ι : Type*} [Fintype ι]
    (c : ι → ℤ) (U : ι → SmoothSU3 WZBarycentricChart) (r : ℝ) : ℂ :=
  ∑ i, (c i : ℂ)*wzOrdinarySimplexIntegral (U i) r

theorem wzOrdinaryChainIntegral_eq (ι : Type*) [Fintype ι]
    (c : ι → ℤ) (U : ι → SmoothSU3 WZBarycentricChart) (r : ℝ) :
    wzDuffyChainIntegral c U r = wzOrdinaryChainIntegral c U r := by
  simp only [wzDuffyChainIntegral,wzOrdinaryChainIntegral,wzDuffyCube_integral_eq_ordinary]

theorem wzLocalFiniteSmoothCycle_ordinary_deformation
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : ι → LocalWZSimplex3) (c : ι → ℤ) (f : ι × Fin 4 → κ)
    (hTrace : ∀ a b : ι × Fin 4, f a = f b → ∀ z ∈ Icc (0 : Duffy2) 1,
      (F a.1).field (Fin.insertNth a.2 0 (wzDuffy2 z)) =
        (F b.1).field (Fin.insertNth b.2 0 (wzDuffy2 z)))
    (hCycle : ∀ k, (∑ a : ι × Fin 4,
      if f a = k then c a.1*wzSimplexFaceSign a.2 else 0) = 0) :
    ∃ P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ,
      ∃ U : ι → SmoothSU3 WZBarycentricChart,
        (∀ i x, x ∈ su3Simplex3Weights →
          (U i).field (0,x) = (F i).field x ∧
          ∃ z w : ℂ, ‖z‖^2+‖w‖^2 = 1 ∧
            (U i).field (1,x) = (P * su3PoleSection (-su3North)) * embeddedSU2Block z w) ∧
        wzOrdinaryChainIntegral c U 0 = wzOrdinaryChainIntegral c U 1 := by
  obtain ⟨P,hP,U,hEnds,hTrans⟩ :=
    wzLocalFiniteSmoothCycle_deforms_without_changing_integral F c f hTrace hCycle
  exact ⟨P,hP,U,hEnds,by simpa only [wzOrdinaryChainIntegral_eq] using hTrans⟩

end SAQG.Foundation.WessZumino
