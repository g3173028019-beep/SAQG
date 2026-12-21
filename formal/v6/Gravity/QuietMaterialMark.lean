import Gravity.QuietMaterialReference

/-! Quiet reference signed registration mark, Eq. (lift:mark).  This follows
from the source embedding, not from requiring a vanishing metric constraint. -/

namespace SAQG.Sections.Gravity.QuietMaterialReference
noncomputable section

def X₁ (rad y : ℝ) : ℝ := rad*Real.cos y
def X₂ (rad y : ℝ) : ℝ := rad*Real.sin y

theorem circle_signed_area (rad y : ℝ) :
    (X₁ rad y * deriv (X₂ rad) y - X₂ rad y * deriv (X₁ rad) y)/2 = rad^2/2 := by
  have H₁ : HasDerivAt (X₁ rad) (rad*(-Real.sin y)) y :=
    (Real.hasDerivAt_cos y).const_mul rad
  have H₂ : HasDerivAt (X₂ rad) (rad*Real.cos y) y :=
    (Real.hasDerivAt_sin y).const_mul rad
  rw [H₁.deriv,H₂.deriv]
  unfold X₁ X₂
  linear_combination (rad^2/2)*Real.sin_sq_add_cos_sq y

/-- On the registered rest angle the block phase is real. The remaining optical
readout is exactly the actual meridian displacement, despite its mixing into
both the compact and the longitudinal coordinates. -/
theorem quiet_fAct (a b z f Z : ℝ) (ha : a ≠ 0) (hab : a^2+b^2=1) :
    let Fs := (f+Z)/Real.sqrt 2
    let Zc := (Z-f)/Real.sqrt 2
    let zbar := z+b*Fs/a
    let L0 := b*z-a*Fs
    (-a*L0+a*b*zbar-Zc)/Real.sqrt 2=f := by
  dsimp only
  let s := Real.sqrt 2
  have hs : s ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs2 : s^2=2 := Real.sq_sqrt (by norm_num)
  change (-a*(b*z-a*((f+Z)/s))+a*b*(z+b*((f+Z)/s)/a)-(Z-f)/s)/s=f
  have H : -a*(b*z-a*((f+Z)/s))+a*b*(z+b*((f+Z)/s)/a) = (f+Z)/s := by
    field_simp [ha,hs]
    linear_combination (f+Z)*hab
  rw [H]
  field_simp [hs]
  linear_combination -f*hs2

theorem quiet_mark_zero (S0 d x y : ℝ) (hd : d ≠ 0) :
    (X₁ (B S0 d x) y * deriv (X₂ (B S0 d x)) y -
      X₂ (B S0 d x) y * deriv (X₁ (B S0 d x)) y)/2
        -(B S0 d 0)^2/2-f S0 d x*d=0 := by
  rw [circle_signed_area]
  unfold f
  field_simp
  ring

#print axioms quiet_fAct
#print axioms quiet_mark_zero
end
end SAQG.Sections.Gravity.QuietMaterialReference
