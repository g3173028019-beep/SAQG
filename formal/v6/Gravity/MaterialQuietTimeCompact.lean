import Gravity.MaterialNativeLabTangents

/-! Exact literal compact components of the quiet time and angular
coordinate tangents, independent of the true radial/axial comparison. -/
open Set Filter Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section

theorem literal_quiet_time_compact_zero (c : ChartParameters) (y dt : ℝ)
    (h : AnalyticAt ℝ (movingU c) (materialRingPoint y,0)) :
    lieRate (movingU c) (movingInv c) (nativeQuietDirection dt 0 0 0) (materialRingPoint y,0)=0 := by
  let q : MovingInput := (materialRingPoint y,0)
  let δ := nativeQuietDirection dt 0 0 0
  have he : (fun t : ℝ => movingU c (straight q δ t))= fun _ => P0 y*G 0 c.θ 0 := by
    funext t
    dsimp only [q,δ]
    rw [quiet_native_straight_at_ring]
    unfold movingU
    rw [zero_offsets_actual_compact]
    simp [referenceCompact,cx,cy,cz,centralSource,axialSource,f,Z,E_zero]
  have hD := h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q δ) (by simp [straight,q])
  have h0 : fderiv ℝ (movingU c) q δ=0 := by
    change HasDerivAt (fun t => movingU c (straight q δ t))
      (fderiv ℝ (movingU c) q δ) 0 at hD
    rw [he] at hD
    exact hD.unique (hasDerivAt_const 0 (P0 y*G 0 c.θ 0))
  change movingInv c q*fderiv ℝ (movingU c) q δ=0
  rw [h0,Matrix.mul_zero]

/-- The full physical quiet time tangent is the native boosted arc-frame
time direction, with the compact component genuinely zero. -/
theorem literal_full_native_quiet_time_tangent (p : Reference) (η R dt : ℝ)
    (hp : SAQG.Quantum.MaterialTwelveRows.SourceRange p) (hR : 0<R)
    (hTube : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0)) :
    targetVelocity (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (nativeQuietDirection dt 0 0 0) (materialRingPoint p.y,0)=
    quietNativeToActual η p.y p.θ (SAQG.Quantum.MaterialTwelveRows.tangentTriple p dt 0 0 0) := by
  apply Prod.ext
  · exact quiet_native_lab_tangent_actual p η R dt 0 0 0 hp hR hTube hF
  · have hC := literal_quiet_time_compact_zero (physicalQuietParams p η) p.y dt hF.compact
    change lieRate (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (nativeQuietDirection dt 0 0 0) (materialRingPoint p.y,0)=_
    rw [hC]
    simp [quietNativeToActual,SAQG.Quantum.MaterialTwelveRows.tangentTriple]

#print axioms literal_quiet_time_compact_zero
#print axioms literal_full_native_quiet_time_tangent
end
end SAQG.Sections.Gravity.MaterialGramConnection

