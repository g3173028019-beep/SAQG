import Dynamics.DressedFixedPort

/-! Three signed settings of an open interval suffice to recover the
quadratic compression coefficient. No analyticity assumption. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def signedQuadratic (a b c t : ℝ) := a+t*b+t^2*c

private theorem signedQuadratic_centered_coefficient (a b c a' b' c' r h : ℝ) (hn : h ≠ 0)
    (hm : signedQuadratic a b c (r-h)=signedQuadratic a' b' c' (r-h))
    (h0 : signedQuadratic a b c r=signedQuadratic a' b' c' r)
    (hp : signedQuadratic a b c (r+h)=signedQuadratic a' b' c' (r+h)) :
    c=c' := by
  have E : (2*h^2)*(c-c')=0 := by
    unfold signedQuadratic at hm h0 hp
    linear_combination hm - 2*h0 + hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))

theorem fixed_signed_port_three_settings (P U L : Matrix ι ι ℝ) (V : Matrix ι κ ℝ)
    (C : Matrix κ κ ℝ) (a r h : ℝ) (hn : h ≠ 0)
    (hS : P.transpose=P) (hP : P*P=P) (hV : V.transpose*V=1)
    (hFit : ∀ t : ℝ, t = r-h ∨ t = r ∨ t = r+h →
      V.transpose*(U+t • L+t^2 • P)*V=C+(a*t+t^2) • (1:Matrix κ κ ℝ)) :
    P*V=V := by
  apply fixed_port_range_of_quadratic_saturation P V hS hP hV
  ext i j
  have e (t : ℝ) (ht : t=r-h ∨ t=r ∨ t=r+h) :
      signedQuadratic ((V.transpose*U*V) i j) ((V.transpose*L*V) i j)
        ((V.transpose*P*V) i j) t =
      signedQuadratic (C i j) (a*(1:Matrix κ κ ℝ) i j) ((1:Matrix κ κ ℝ) i j) t := by
    have H := hFit t ht
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul] at H
    have H' := congrArg (fun Z : Matrix κ κ ℝ => Z i j) H
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at H'
    unfold signedQuadratic
    rw [H']
    ring
  exact signedQuadratic_centered_coefficient _ _ _ _ _ _ r h hn
    (e (r-h) (.inl rfl)) (e r (.inr (.inl rfl))) (e (r+h) (.inr (.inr rfl)))

#print axioms fixed_signed_port_three_settings
end SAQG.Full.Dynamics
