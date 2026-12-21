import Rank9Rates
import Quiet9Angular

/-! Identify the four physical tangent vectors, with the original
native order t,z,x,y, and prove orthogonality of all six normal columns. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.Quiet9
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2200
attribute [local irreducible] movingLaboratory movingU movingInv


open SAQG.Quantum.MaterialTwelveRows
  (SourceRange nativeNormalBasis tangentTriple tangentBasis tangentReads reads_are_pairings
   actual_six_normal_tangent_rows)

/-- Only the native frame uses t,z,x,y. Physical subscripts remain t,x,z,y. -/
def nativeOrder : Fin 4 → MovingInput := ![d0,d2,d1,d3]

theorem rank_tangent (p : ChartParameters) (y : ℝ) (h : SourceRange (rankRef p y)) (i : Fin 4) :
    targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (nativeOrder i) (atZ y 0) =
      quietNativeToActual p.η y p.θ (tangentBasis (rankRef p y) i) := by
  have hd : p.d ≠ 0 := h.dpos.ne'
  have hh : 0 < p.S0^2-p.d^2 := h.radius
  have hF := analytic_z p y 0 hd hh
  have d0eq : d0 = nativeQuietDirection 1 0 0 0 := by
    simp [d0,literalQuietTimeAxis,quietTimeWidthShift,nativeQuietDirection]
  apply Prod.ext
  · obtain ⟨R,hR,ht⟩ := meridian_tube_exists p.S0 p.d hh
    have L (a b c d : ℝ) := quiet_native_lab_tangent_actual (rankRef p y) p.η R a b c d h hR
      (fun u hu => (ht u hu).1) hF
    fin_cases i
    · change (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) d0 (atZ y 0)).1 = _
      rw [d0eq]
      exact L 1 0 0 0
    · exact L 0 1 0 0
    · exact L 0 0 1 0
    · exact L 0 0 0 1
  · change cur p (nativeOrder i) (atZ y 0) = rot p.θ (tangentBasis (rankRef p y) i).compact
    fin_cases i
    · have H := original_actual_quiet_time_velocity_vector p (atZ y 0) h.apos.ne' h.mix hF
      have e : cur p d0 (atZ y 0) = 0 := congrArg Prod.snd H
      simp [nativeOrder,e,tangentBasis,tangentTriple,rot]
    · simp [nativeOrder,cur_z p y 0 hd hh,axialBody_zero,tangentBasis,tangentTriple,rankRef]
    · simp [nativeOrder,cur_x0 p y hd hh,tangentBasis,tangentTriple,rankRef,l]
    · have e : cur p d3 (atZ y 0) = rot p.θ (J y) := angular_rate p y hd hh
      simp [nativeOrder,e,tangentBasis,tangentTriple,rankRef]

theorem rank_normal_index (p : ChartParameters) (y : ℝ) (h : SourceRange (rankRef p y))
    (j : Fin 6) (i : Fin 4) :
    targetPair p.κ (rankNormal p y j) (targetVelocity (movingLaboratory p) (movingU p)
      (movingInv p) (nativeOrder i) (atZ y 0)) = 0 := by
  rw [rank_tangent p y h i,rankNormal,targetPair_symm,quiet_native_to_actual_isometry]
  let q := rankRef p y
  have row : tangentReads q (nativeNormalBasis q j) i = 0 :=
    congrArg (fun M : Matrix (Fin 4) (Fin 6) ℝ => M i j) (actual_six_normal_tangent_rows q h)
  rw [reads_are_pairings] at row
  fin_cases i <;> exact row

theorem rank_normal (p : ChartParameters) (y : ℝ) (h : SourceRange (rankRef p y))
    (j : Fin 6) : ∀ u ∈ ({d0,d1,d2,d3} : Set MovingInput),
    targetPair p.κ (rankNormal p y j) (targetVelocity (movingLaboratory p) (movingU p)
      (movingInv p) u (atZ y 0)) = 0 := by
  intro u hu
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact rank_normal_index p y h j 0
  · exact rank_normal_index p y h j 2
  · exact rank_normal_index p y h j 1
  · exact rank_normal_index p y h j 3

#print axioms rank_tangent
#print axioms rank_normal
end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

