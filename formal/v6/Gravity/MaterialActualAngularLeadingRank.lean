import Gravity.MaterialActualAngularH0Coefficients
import Gravity.MaterialQuietNativeFrame

/-! The source leading rank bound consumes the direct angular rates
of its actual quiet seed frame and the exact compensated R0 geometry,
rather than freely supplied c1 and c2. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix
open scoped BigOperators Matrix Matrix.Norms.Operator ComplexConjugate
namespace SAQG.Sections.Gravity.MaterialGramConnection

open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic SAQG.Quantum.MaterialPhaseBounds
open SAQG.Quantum.MaterialRankClosure SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialTwelveRows (SourceRange B0 slipVector phaseVector)
open SAQG.Sections.Gravity.QuietMaterialReference

private theorem exact_off_scale (a : ℝ) (u v : ℂ) :
    a • off u v=off ((a:ℂ)*u) ((a:ℂ)*v) := by
  rw [real_smul_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [off,map_mul,mul_neg]

private theorem exact_off_sub (u v x y : ℂ) : off u v-off x y=off (u-x) (v-y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [off,map_sub] <;> ring

theorem original_actual_R0_is_true_offblock_matrix (p : Reference) :
    ∃ u v : ℂ,R0 p=off u v := by
  unfold R0 rawR0 W Zaxis Rz
  rw [exact_off_scale,exact_off_scale,exact_off_sub,exact_off_scale]
  exact ⟨_,_,rfl⟩

theorem original_actual_ring_seed_slip_laboratory_angular_rates
    (p : Reference) :
    deriv (fun y=>(quietNativeToActual p.η y p.θ (slipVector p)).1 3) p.y =
      (quietNativeToActual p.η p.y p.θ (originalRingSlipAngularSeedRate p)).1 3 ∧
    deriv (fun y=>(quietNativeToActual p.η y p.θ (slipVector p)).1 4) p.y =
      (quietNativeToActual p.η p.y p.θ (originalRingSlipAngularSeedRate p)).1 4 := by
  have L (y : ℝ) : (quietNativeToActual p.η y p.θ (slipVector p)).1 3 =
      -(2/B0 p)*Real.sin y := by simp [quietNativeToActual,slipVector]
  have R (y : ℝ) : (quietNativeToActual p.η y p.θ (slipVector p)).1 4 =
      (2/B0 p)*Real.cos y := by simp [quietNativeToActual,slipVector]
  constructor
  · simp_rw [L]
    rw [((Real.hasDerivAt_sin p.y).const_mul (-(2/B0 p))).deriv]
    simp [quietNativeToActual,originalRingSlipAngularSeedRate]
    ring
  · simp_rw [R]
    rw [((Real.hasDerivAt_cos p.y).const_mul (2/B0 p)).deriv]
    simp [quietNativeToActual,originalRingSlipAngularSeedRate]
    ring

/-- For the original actual quiet ring seed coefficients, the verified
second harmonic has a strict quantitative leading margin at every
angle. Finite gradient-error control and analytic extension of the
seed vector fields still have to be verified separately. -/
theorem original_actual_H0_angular_leading_rank_margin
    (p : Reference) (h : SourceRange p) (hs : 0<p.S0) (α slot : ℝ) (ha : α≠0) :
    0<7/15-Real.sqrt 3/16 ∧
    7/15-Real.sqrt 3/16≤-(nativeLeadingMatrix α
      (originalH0AngularQContribution p (originalRingSlipAngularSeedRate p))
      (originalH0AngularQContribution p (originalRingPhaseAngularSeedRate p)) slot p.y).det := by
  obtain ⟨g1,g2⟩ := original_actual_H0_angular_projection_coefficients p h
  rw [g1,g2]
  obtain ⟨u,v,hR⟩ := original_actual_R0_is_true_offblock_matrix p
  have hnorm : normSq p.κ (off u v)=1 := by
    rw [←hR,normSq]
    exact (explicit_R0_geometry p h).1
  have T := physical_harmonic_rank_from_compact_geometry p.S0 p.d p.κ p.θ p.y α slot u v
    hs h.dpos h.κpos h.radius h.compact_radius h.θpos h.θπ hnorm ha
  simpa only [originA, hR] using T

#print axioms original_actual_R0_is_true_offblock_matrix
#print axioms original_actual_ring_seed_slip_laboratory_angular_rates
#print axioms original_actual_H0_angular_leading_rank_margin
end SAQG.Sections.Gravity.MaterialGramConnection
