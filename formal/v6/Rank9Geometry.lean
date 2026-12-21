import Rank9Compact
import Quiet9Normal
/-! The actual six covariant second forms in the same native basis in
which the normal tests were constructed. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.Quiet9
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (nativeNormalBasis SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 2500
attribute [local irreducible] movingLaboratory movingU movingInv

open SAQG.Quantum.MaterialTwelveRows (Vector meridianVector)
open SAQG.Quantum.MaterialExtrinsic (transported testC testZ transported_testC transported_testZ)
open SAQG.Quantum.MaterialRankClosure (actualResponse actualResponse_entries actual_six_spatial_determinant)


def nativeForm (p : ChartParameters) (y : ℝ) : Fin 6 → Vector :=
  ![⟨0,-p.a*F2 p,-1/(2*B p.S0 p.d 0),0,-(xWidth p.a p.η)^2,accX p⟩,
    ⟨0,0,-B p.S0 p.d 0,0,0,bracket t3 (J y)⟩,
    ⟨0,0,0,0,0,(-1/2:ℝ) • bracket (Kx p.κ p.k p.θ (l p)) (J y)⟩,
    ⟨0,0,0,0,0,(-1/2:ℝ) • bracket (Kz p.k p.θ) (J y)⟩,
    ⟨0,0,0,0,-(bWidth p.b p.η)^2,latB p⟩,
    ⟨0,0,0,0,-(xWidth p.a p.η*bWidth p.b p.η),l p • latB p⟩]

theorem nativeForm_actual (p : ChartParameters) (y : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) (i : Fin 6) :
    form p y (rankPairs i).1 (rankPairs i).2 =
      quietNativeToActual p.η y p.θ (nativeForm p y i) := by
  apply Prod.ext
  · have x := (symm p y hd hh d1 d3).trans rfl
    have z := (symm p y hd hh d2 d3).trans rfl
    fin_cases i <;> simp [rankPairs,nativeForm,quietNativeToActual,boostedLong,boostedTime,
      x,z,lab_xx p y hd hh,lab_yy p y hd hh,lab_yx p y hd hh,lab_yz p y hd hh,
      lab_zz p y hd hh,lab_xz p y hd hh]
    all_goals funext j; fin_cases j <;> simp
  · fin_cases i
    · exact compact_xx p y hd hh
    · exact compact_yy p y hd hh
    · exact compact_xy p y hd hh
    · exact compact_zy p y hd hh
    · exact compact_zz p y hd hh
    · exact compact_xz p y hd hh

def nativeRead (p : ChartParameters) (y : ℝ) (V : Vector) : Fin 6 → ℝ :=
  fun i => -2 * SAQG.Quantum.MaterialTwelveRows.targetPair p.κ V (nativeForm p y i)

theorem nativeRead_actual (p : ChartParameters) (y : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) (i j : Fin 6) :
    rankMatrix p y i j = nativeRead p y (nativeNormalBasis (rankRef p y) j) i := by
  rw [rankMatrix,Matrix.of_apply,rankNormal,nativeForm_actual p y hd hh,quiet_native_to_actual_isometry]
  rfl

#print axioms nativeForm_actual

end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

