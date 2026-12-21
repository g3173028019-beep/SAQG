import Gravity.ReggeNormalGramJet
import Gravity.SignedGramAngle

/-! Intrinsic nonlinear normal-wedge gauge. Adding actual hinge-tangent
vectors to representatives does not affect the Schur quotient; rescaling
the two rays changes the Gram packet homogeneously and leaves the
signed logarithmic angle invariant with its prescribed orientation.
Real chart compatibility of ray representatives is a separate
geometric task. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open SignedGramAngle
noncomputable section
set_option maxHeartbeats 750000

theorem scalarSchur_shift_scale
    (A B C U V X Y Q l m a b c d : ℝ) (h : A*C-B^2≠0) :
    scalarSchur A B C (l*U+a*A+b*B) (l*V+a*B+b*C)
      (m*X+c*A+d*B) (m*Y+c*B+d*C)
      (l*m*Q+l*(c*U+d*V)+m*(a*X+b*Y)+a*c*A+(a*d+b*c)*B+b*d*C)=
      l*m*scalarSchur A B C U V X Y Q := by
  unfold scalarSchur
  field_simp [h]
  <;> ring

def scaledWedgeOrientation (pos : Bool) (c : ℝ) : Bool :=
  if 0<c then pos else !pos

theorem signedWedge_scaled_area (pos : Bool) (r s q l m : ℝ) (hl : l≠0) (hm : m≠0) :
    signedArea (scaledWedgeOrientation pos (l*m)) (l^2*r) (m^2*s) (l*m*q)=
      (l*m)*signedArea pos r s q := by
  have hD : gramDiscriminant (l^2*r) (m^2*s) (l*m*q) =
      (l*m)^2*gramDiscriminant r s q := by unfold gramDiscriminant; ring
  unfold signedArea scaledWedgeOrientation
  rw [hD,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  have hn : l*m≠0 := mul_ne_zero hl hm
  by_cases h : 0<l*m
  · cases pos <;> simp [h,abs_of_pos h] <;> ring
  · have h' : l*m<0 := lt_of_le_of_ne (le_of_not_gt h) hn
    cases pos <;> simp [h,abs_of_neg h'] <;> ring

theorem signedWedge_scaled_angle (pos : Bool) (r s q l m : ℝ) (hl : l≠0) (hm : m≠0) :
    signedAngle (scaledWedgeOrientation pos (l*m)) (l^2*r) (m^2*s) (l*m*q)=
      signedAngle pos r s q := by
  unfold signedAngle
  rw [signedWedge_scaled_area pos r s q l m hl hm,←mul_add,←mul_sub,
    mul_div_mul_left _ _ (mul_ne_zero hl hm)]

/-- The normalized signed angle itself is invariant under any two
nonzero representative rescalings with the corresponding sign
marking. The branch rule is algebraic and remains explicit. -/
theorem intrinsic_wedge_quotient_gauge (A B C U V X Y R S Q l m a b c d : ℝ)
    (pos : Bool) (hGram : A*C-B^2≠0) (hl : l≠0) (hm : m≠0) :
    let u₁ := l*U+a*A+b*B
    let u₂ := l*V+a*B+b*C
    let v₁ := m*X+c*A+d*B
    let v₂ := m*Y+c*B+d*C
    let rr := l*l*R+l*(a*U+b*V)+l*(a*U+b*V)+a*a*A+(a*b+b*a)*B+b*b*C
    let ss := m*m*S+m*(c*X+d*Y)+m*(c*X+d*Y)+c*c*A+(c*d+d*c)*B+d*d*C
    let qq := l*m*Q+l*(c*U+d*V)+m*(a*X+b*Y)+a*c*A+(a*d+b*c)*B+b*d*C
    signedAngle (scaledWedgeOrientation pos (l*m))
      (scalarSchur A B C u₁ u₂ u₁ u₂ rr)
      (scalarSchur A B C v₁ v₂ v₁ v₂ ss)
      (scalarSchur A B C u₁ u₂ v₁ v₂ qq)=
      signedAngle pos (scalarSchur A B C U V U V R)
        (scalarSchur A B C X Y X Y S) (scalarSchur A B C U V X Y Q) := by
  dsimp only
  rw [scalarSchur_shift_scale A B C U V U V R l l a b a b hGram,
    scalarSchur_shift_scale A B C X Y X Y S m m c d c d hGram,
    scalarSchur_shift_scale A B C U V X Y Q l m a b c d hGram,←pow_two,←pow_two]
  exact signedWedge_scaled_angle _ _ _ _ _ _ hl hm

#print axioms scalarSchur_shift_scale
#print axioms signedWedge_scaled_angle
#print axioms intrinsic_wedge_quotient_gauge
end
end SAQG.Sections.Gravity.ReggeInterpolation
