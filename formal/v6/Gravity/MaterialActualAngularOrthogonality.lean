import Gravity.MaterialActualAngularLeadingRank

/-! The only angular contribution to the projected phase coordinate
is the genuine H₀ component: all four other readings vanish by actual
laboratory radial/azimuthal orthogonality and compact trace identities. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic SAQG.Quantum.MaterialPhaseBounds
open SAQG.Quantum.MaterialRankClosure SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialTwelveRows (SourceRange Vector slipVector phaseVector slip_transport)
open SAQG.Sections.Gravity.QuietMaterialReference

abbrev quietRingPair := SAQG.Quantum.MaterialTwelveRows.targetPair

private theorem actual_pair_cyclic (κ : ℝ) (K X R : M3) :
    pair κ K (bracket X R) = pair κ (bracket K X) R := by
  simp only [pair,bracket,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub]
  rw [← Matrix.mul_assoc K,← Matrix.mul_assoc K,Matrix.trace_mul_cycle K R X]

private theorem actual_pair_self_bracket (κ : ℝ) (X Y : M3) :
    pair κ X (bracket Y X) = 0 := by
  rw [pair_symm]
  unfold pair bracket
  rw [Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_mul_cycle Y X X,sub_self]
  simp

private theorem actual_phase_angular_block (p : Reference) :
    Block (normalizedPhaseCurrent p.d p.κ p.θ) := by
  intro i j h
  unfold normalizedPhaseCurrent phaseCurrent
  rw [Matrix.smul_apply,EulerRight_block _ _ _ _ _ i j h,smul_zero]

private theorem actual_Jprime_angular_phase_orthogonal (p : Reference) :
    pair p.κ (opVelocity J p.y) (normalizedPhaseCurrent p.d p.κ p.θ) = 0 := by
  have Jd : opVelocity J p.y=bracket t3 (J p.y) := (actual_J_angular_derivative p.y).deriv
  rw [Jd,pair_symm,actual_pair_cyclic]
  have B : Block (bracket (normalizedPhaseCurrent p.d p.κ p.θ) t3) := by
    intro i j hij
    unfold bracket
    change (_*t3) i j-(t3*_) i j=0
    rw [t3,Matrix.mul_diagonal,Matrix.diagonal_mul,actual_phase_angular_block p i j hij]
    simp
  rw [pair_symm]
  exact actual_J_block_orthogonal p.κ p.y _ B

theorem original_actual_quiet_ring_angular_rate_is_orthogonal_to_slip_phase
    (p : Reference) :
    quietRingPair p.κ (slipVector p) (originalRingSlipAngularSeedRate p) = 0 ∧
    quietRingPair p.κ (phaseVector p) (originalRingSlipAngularSeedRate p) = 0 ∧
    quietRingPair p.κ (slipVector p) (originalRingPhaseAngularSeedRate p) = 0 ∧
    quietRingPair p.κ (phaseVector p) (originalRingPhaseAngularSeedRate p) = 0 := by
  have Jd : opVelocity J p.y=bracket t3 (J p.y) := (actual_J_angular_derivative p.y).deriv
  have JP := actual_Jprime_angular_phase_orthogonal p
  rw [Jd] at JP
  have PJ := (pair_symm p.κ _ _).trans JP
  have JC : pair p.κ (J p.y) (bracket (J p.y)
      (normalizedPhaseCurrent p.d p.κ p.θ))=0 := by
    rw [actual_pair_cyclic]
    simp [bracket,pair]
  have JK : pair p.κ (J p.y) (bracket t3 (J p.y))=0 :=
    actual_pair_self_bracket _ _ _
  have KC : pair p.κ (normalizedPhaseCurrent p.d p.κ p.θ)
      (bracket (J p.y) (normalizedPhaseCurrent p.d p.κ p.θ))=0 :=
    actual_pair_self_bracket _ _ _
  rw [show quietRingPair p.κ (slipVector p) (originalRingSlipAngularSeedRate p) =
      (-2/p.d^2)*((-2/p.d^2)*pair p.κ (J p.y) (opVelocity J p.y)) by
        simp [quietRingPair,SAQG.Quantum.MaterialTwelveRows.targetPair,slipVector,
          originalRingSlipAngularSeedRate,slip_transport,pair_smul_left,pair_smul_right]]
  simp only [quietRingPair,SAQG.Quantum.MaterialTwelveRows.targetPair,slipVector,phaseVector,
    originalRingSlipAngularSeedRate,originalRingPhaseAngularSeedRate,slip_transport,
    pair_smul_left,pair_smul_right,PJ,Jd,JK,JC,KC,zero_mul,mul_zero,neg_zero,add_zero,
    and_self]

#print axioms original_actual_quiet_ring_angular_rate_is_orthogonal_to_slip_phase
end SAQG.Sections.Gravity.MaterialGramConnection
