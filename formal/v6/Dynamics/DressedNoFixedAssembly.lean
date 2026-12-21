import Dynamics.DressedNoFixedMatch

/-! The original bare isometry and physically signed quadratic body rule
are incompatible with a single fitted fixed column on three nearby settings. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]

theorem no_fixed_column_of_signed_body_and_bare_mismatch
    (E V : Matrix ι κ ℝ) (D L R : Matrix ι ι ℝ)
    (C : Matrix κ κ ℝ) (a r h gb g : ℝ) (hn : h ≠ 0)
    (hE : E.transpose*E=1) (hV : V.transpose*V=1)
    (hBare : E.transpose*R*E=gb • (1:Matrix κ κ ℝ))
    (hDiff : gb ≠ g)
    (hFit : ∀ t : ℝ, t = r-h ∨ t = r ∨ t = r+h →
      V.transpose*(D+t • L+t^2 • (E*E.transpose))*V=C+(a*t+t^2) • (1:Matrix κ κ ℝ)) :
    V.transpose*R*V ≠ g • (1:Matrix κ κ ℝ) := by
  classical
  let P := E*E.transpose
  have hP : P*P=P := by
    unfold P
    rw [Matrix.mul_assoc E E.transpose (E*E.transpose),
      ← Matrix.mul_assoc E.transpose E E.transpose,hE,Matrix.one_mul]
  have hS : P.transpose=P := by simp [P,Matrix.transpose_mul]
  have hr := fixed_signed_port_three_settings P D L V C a r h hn hS hP hV hFit
  exact no_fixed_port_when_bare_scalar_differs E V R gb g hE hV hr hBare hDiff

#print axioms no_fixed_column_of_signed_body_and_bare_mismatch
end SAQG.Full.Dynamics
