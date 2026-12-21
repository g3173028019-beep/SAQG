import Spatial9Limit
import Quiet9
import Rank9

/-! The six actual quiet contractions and the spatial solution.
All entries are read on the same registered circular chart. -/
open Matrix Filter Set
open scoped BigOperators Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 2800
set_option autoImplicit false
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

attribute [local irreducible] movingLaboratory movingU movingInv

def axis : Fin 4 → MovingInput := ![d0,d1,d2,d3]

def quiet (p : ChartParameters) (y : ℝ) : Normals :=
  fun j => Matrix.of fun i k =>
    -2 * targetPair p.κ (rankNormal p y j) (form p y (axis i) (axis k))

theorem quiet_block (p : ChartParameters) (y : ℝ) :
    six (quiet p y) = rankMatrix p y := by
  ext i j
  fin_cases i <;> rfl

theorem quiet_nonsingular (p : ChartParameters) (y : ℝ) (h : SourceRange (rankRef p y)) :
    (six (quiet p y)).det ≠ 0 := by
  rw [quiet_block]
  exact rank_det p y h

def quietSpace (r ℓ : ℝ) : Space := ![0, 0, 0, 0, -2*ℓ*r, 2*r]

private theorem solve_at (A : Normals) (h : (six A).det ≠ 0) (r ℓ c : ℝ)
    (eq : ∀ i, A i 0 0 + (2*r) * A i 1 2 - (2*ℓ*r)*A i 2 2 + (2*c)*A i 0 3 = 0) :
    recover A ![0,0,c] = expected r ℓ c := by
  have w : quietSpace r ℓ ᵥ* six A = rhs A ![0,0,c] := by
    funext i
    simp [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,quietSpace,six,rhs]
    linarith [eq i]
  have z : rhs A ![0,0,c] ᵥ* (six A)⁻¹ = quietSpace r ℓ := by
    rw [←w,vecMul_vecMul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), vecMul_one]
  unfold recover
  rw [z]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [assemble,quietSpace,expected]

theorem quiet_recovery (p : ChartParameters) (y c : ℝ)
    (h : SourceRange (rankRef p y)) (hη : 0 < p.η) :
    recover (quiet p y) ![0,0,c] = expected (r p) (Quiet9.l p) c := by
  apply solve_at _ (quiet_nonsingular p y h)
  intro i
  have H := quiet_six_pairings p y h.dpos.ne' h.radius h.apos h.bpos hη h.mix (rankNormal p y) c i
  change -2*targetPair p.κ (rankNormal p y i) (form p y d0 d0) +
    2*r p * (-2*targetPair p.κ (rankNormal p y i) (form p y d1 d2)) -
    2*Quiet9.l p*r p * (-2*targetPair p.κ (rankNormal p y i) (form p y d2 d2)) +
    2*c * (-2*targetPair p.κ (rankNormal p y i) (form p y d0 d3)) = 0
  simp only [targetPair_symm p.κ (rankNormal p y i)]
  linear_combination -2 * H

#print axioms quiet_nonsingular
#print axioms quiet_recovery
end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
