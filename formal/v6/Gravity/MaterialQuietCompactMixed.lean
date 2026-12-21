import Gravity.MaterialGramConnection

/-! Exact moving compact cross curvature for a separated (P(y)B(x))
factor. It is the genuine source for the signed off-block spatial rows. -/
open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 850000

/-- Along a right factor B, the transported left body current from the
other factor differentiates to (Y X-X Y), with no assumption of
simultaneous diagonalization or commutation. -/
theorem transported_current_right_derivative (B C : ℝ→M3) (J dB dC : M3) (s : ℝ)
    (hB : HasDerivAt B dB s) (hC : HasDerivAt C dC s)
    (hInv : ∀ᶠ x in 𝓝 s, C x*B x=1) (hInvR : B s*C s=1) :
    let X := C s*dB
    let Y := C s*J*B s
    HasDerivAt (fun x => C x*J*B x) (Y*X-X*Y) s := by
  dsimp only
  have hV := (hasDerivAt_const s J).fun_mul hB
  simp only [zero_mul,zero_add] at hV
  have h := actual_left_log_rate hB hC hV hInv hInvR
  have hEq : (C s*J*B s)*(C s*dB)=C s*(J*dB) := by
    calc
      _ = C s*J*(B s*C s)*dB := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hInvR,Matrix.mul_assoc]
  rw [hEq]
  simpa only [Matrix.mul_assoc] using h

/-- At right/left separated compact factors the covariant angular mixed
component is minus half the commutator of the true body currents. -/
theorem actual_compact_mixed_covariant_response (B C : ℝ→M3) (J dB dC : M3) (s : ℝ)
    (hB : HasDerivAt B dB s) (hC : HasDerivAt C dC s)
    (hInv : ∀ᶠ x in 𝓝 s, C x*B x=1) (hInvR : B s*C s=1) :
    let X := C s*dB
    let Y := C s*J*B s
    compactCovRate X Y (deriv (fun x => C x*J*B x) s)=
      (-1/2:ℝ) • bracket X Y := by
  dsimp only
  rw [(transported_current_right_derivative B C J dB dC s hB hC hInv hInvR).deriv]
  unfold compactCovRate bracket
  module

theorem separated_compact_mixed_response_of_normal (B C : ℝ→M3) (J dB dC R : M3)
    (κ s : ℝ) (hB : HasDerivAt B dB s) (hC : HasDerivAt C dC s)
    (hInv : ∀ᶠ x in 𝓝 s, C x*B x=1) (hInvR : B s*C s=1) :
    let X := C s*dB
    let Y := C s*J*B s
    (-2:ℝ) * pair κ (compactCovRate X Y (deriv (fun x => C x*J*B x) s)) R =
      pair κ (bracket X Y) R := by
  dsimp only
  rw [actual_compact_mixed_covariant_response B C J dB dC s hB hC hInv hInvR,
    pair_smul_left]
  ring

#print axioms separated_compact_mixed_response_of_normal
#print axioms transported_current_right_derivative
#print axioms actual_compact_mixed_covariant_response
end
end SAQG.Sections.Gravity.MaterialGramConnection

