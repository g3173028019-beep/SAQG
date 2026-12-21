import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Part V, “Why a local switch cannot simply be assumed”.
Bounded field observables on a complex Hilbert space, with a real-analytic
translated commutator in the tube part. Analyticity of the actual compressed
evolution is an explicit input, not a claim about all local switches. -/
namespace SAQG.Release.Detector
open Set Filter
open scoped InnerProductSpace Topology

abbrev FieldOp (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

section LocalEffect
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A physical effect: a positive operator below 1 in Loewner order. -/
structure Effect where
  op : FieldOp H
  nonneg : 0 ≤ op
  le_one : op ≤ 1

/-- The causal exterior is treated as an actual subset of the bounded field
algebra. Cyclicity is density, not an assertion of separability. -/
def Cyclic (E : Set (FieldOp H)) (Ω : H) : Prop :=
  Dense ((fun A : FieldOp H => A Ω) '' E)

/-- Vacuum expectation zero implies the effect annihilates the vacuum. The
square root is constructed by Mathlib's positive functional calculus. -/
theorem dark_annihilates_vacuum (E : Effect (H:=H)) (Ω : H)
    (dark : ⟪Ω, E.op Ω⟫_ℂ = 0) : E.op Ω = 0 := by
  let root := CFC.sqrt E.op
  have hroot : root * root = E.op := CFC.sqrt_mul_sqrt_self E.op E.nonneg
  have hs : IsSelfAdjoint root := (CFC.sqrt_nonneg E.op).isSelfAdjoint
  have hadj : ContinuousLinearMap.adjoint root = root := hs.star_eq
  have hh : ⟪root Ω, root Ω⟫_ℂ = 0 := by
    calc
      _ = ⟪Ω, (ContinuousLinearMap.adjoint root) (root Ω)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right root Ω (root Ω)).symm
      _ = ⟪Ω, E.op Ω⟫_ℂ := by rw [hadj, ← hroot]; rfl
      _ = 0 := dark
  have hz := (inner_self_eq_zero (𝕜 := ℂ)).1 hh
  rw [← hroot]
  change root (root Ω) = 0
  rw [hz, map_zero]

/-- Exact darkness, exterior locality, and exterior vacuum cyclicity together
force the whole effect to be trivial. It does not assume B=√E commutes:
the proof commutes E itself after proving EΩ=0 as a separate theorem. -/
theorem no_exactly_dark_local_effect (E : Effect (H:=H)) (Ω : H)
    (exterior : Set (FieldOp H)) (cyc : Cyclic exterior Ω)
    (locality : ∀ A ∈ exterior, Commute E.op A)
    (dark : ⟪Ω, E.op Ω⟫_ℂ = 0) : E.op = 0 := by
  have hv := dark_annihilates_vacuum E Ω dark
  let orbit := (fun A : FieldOp H => A Ω) '' exterior
  have hEq : Set.EqOn E.op (fun _ => (0:H)) orbit := by
    rintro v ⟨A, hA, rfl⟩
    have ha : E.op (A Ω) = A (E.op Ω) :=
      DFunLike.congr_fun (locality A hA).eq Ω
    rw [ha, hv, map_zero]
  have hh := hEq.closure E.op.continuous continuous_const
  change Dense orbit at cyc
  rw [cyc.closure_eq] at hh
  ext x
  exact hh (mem_univ x)

end LocalEffect

section Tube
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Compressing a localized interaction against bounded-energy register
vectors supplies such a field operator. The shift transports a field
observable to the timelike-translated region. -/
def fieldComm (A B : FieldOp H) : FieldOp H := A*B - B*A

/-- Exact-data formulation of the timelike-tube and irreducibility input. It
is a theorem of a chosen vacuum representation, not a conclusion obtained
from a single balanced pulse or from discrete cut chronology. -/
def ScalarTube (translate : ℝ → FieldOp H → FieldOp H)
    (exterior : Set (FieldOp H)) : Prop :=
  ∀ A : FieldOp H, (∀ t B, B ∈ exterior → Commute A (translate t B)) →
    ∃ z : ℂ, A = z • (1 : FieldOp H)

/-- Identity-theorem step of the local-switch obstruction. In the manuscript
analyticity is to be supplied by conservation of the separated energy and the
bounded-energy spectral cut on matrix elements. A bare no-signalling claim
or finite-dimensional trace identity cannot supply it. -/
theorem analytic_matrix_element_scalar (translate : ℝ → FieldOp H → FieldOp H)
    (exterior : Set (FieldOp H)) (tube : ScalarTube translate exterior)
    (A : FieldOp H)
    (hAnalytic : ∀ B ∈ exterior,
      AnalyticOnNhd ℝ (fun t => fieldComm A (translate t B)) univ)
    (hLocal : ∀ B ∈ exterior,
      (fun t => fieldComm A (translate t B)) =ᶠ[𝓝 (0:ℝ)] fun _ => 0) :
    ∃ z : ℂ, A = z • (1 : FieldOp H) := by
  apply tube A
  intro t B hB
  have hGlobal := (hAnalytic B hB).eq_of_eventuallyEq
    (g := fun _ : ℝ => (0 : FieldOp H)) analyticOnNhd_const (hLocal B hB)
  exact sub_eq_zero.mp (congrFun hGlobal t)

#print axioms dark_annihilates_vacuum
#print axioms no_exactly_dark_local_effect
#print axioms analytic_matrix_element_scalar
end Tube
end SAQG.Release.Detector
